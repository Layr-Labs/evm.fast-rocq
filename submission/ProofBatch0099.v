From Candidate Require Import ProofBatch0005 ProofBatch0054 ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0008 ProofBatch0058 ProofBatch0009 ProofBatch0012 ProofBatch0033 ProofBatch0027 ProofBatch0010 ProofBatch0098 ProofBatch0022 ProofBatch0006 ProofBatch0057 ProofBatch0018 ProofBatch0011 ProofBatch0062 ProofBatch0046 ProofBatch0056 ProofBatch0036 ProofBatch0014 ProofBatch0007 ProofBatch0020 ProofBatch0080 ProofBatch0023 ProofBatch0042 ProofBatch0015 ProofBatch0028 ProofBatch0045 ProofBatch0019 ProofBatch0041 ProofBatch0024 ProofBatch0026 ProofBatch0037 ProofBatch0035 ProofBatch0075 ProofBatch0091 ProofBatch0094 ProofBatch0097 ProofBatch0092 ProofBatch0096 ProofBatch0095 ProofBatch0089 ProofBatch0090 ProofBatch0066 ProofBatch0016 ProofBatch0082 ProofBatch0047 ProofBatch0081 ProofBatch0013 ProofBatch0038 ProofBatch0039 ProofBatch0034 ProofBatch0052 ProofBatch0072 ProofBatch0084 ProofBatch0063 ProofBatch0043 ProofBatch0044 ProofBatch0085 ProofBatch0077 ProofBatch0083 ProofBatch0055 ProofBatch0059 ProofBatch0073 ProofBatch0064 ProofBatch0030 ProofBatch0078 ProofBatch0079 ProofBatch0088 ProofBatch0086 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0049 ProofBatch0070 ProofBatch0031 ProofBatch0076 ProofBatch0065 ProofBatch0025 ProofBatch0074 ProofBatch0067 ProofBatch0071 ProofBatch0068 ProofBatch0061 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0017 ProofBatch0032 ProofBatch0060 ProofBatch0087 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module QcHB.
Import Qac.
Import QjN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx Qgx Qy8 QaM Qbp Ql4.
Import QbON QWy Qci Qbu QJ QOU Qa2 QbV Qbw ProtectedGlobal Qjb QXc Qaa Qab Qce Qah QcK Qa7.
Import Qb3B QTa QjR.
Import QciT Qb3C QrS Qgg Qb2b QhS Qdr Qwn Qa8.
Import QaMl QTA QO9 QkZ.
Definition YjXT:=[strlit "out_start";strlit "out_size"].
Definition YdJO key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition YjYk op:=YdJO "os" "out_start"(YdJO "osz" "out_size"(Y2l(YnY op))).
Definition Ygtr(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->
prefix_target Ygtr YjXT(YapX op)=Some(YjYk op).
Proof. intros[->| ->];reflexivity. Qed.
Import QXc QfI QbU QjR Qax Qaf Qy7.
Definition Yb5l op:=before_mark Ygtr(YapX op).

Lemma YjYj {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=Yi ->YD s ev ->evaluate(Yb5l op,s)=(None,t) ->
YD t ev /\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbXS(YuS[72])(fun _ _=>false)YGO(Yb5l op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:YoO(Yb5l op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")Yme(Yb5l op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yao _ _(proj1 active_writer_table)(Yb5l op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YeI(Yb5l op)s addr).
{ apply(YbXT(YuS[72])(fun _ _=>false)YGO _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(Yeh YY2 YGO setup_reads_only u f args b ls rt(YN _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT YY2 YGO setup_reads_only _(set_locals ls(dec_clock u))_ st(YN _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(Yzq _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i & w & [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YgH(Yb5l op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.

Lemma YgV7 {F} root(start s t:state 64 F)key name tail a b c d rv:
code start=Yi ->reached root start(YdJO key name tail)s ->
FLOOKUP(locals s)(strlit name)=Some(YiK a b c d) ->
evaluate(YdJO key name tail,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start tail u /\Yx u=Yx s /\locals u=locals s |+ (strlit key,ValWord(Yhb a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C At V E;destruct(YAU _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & w & z & last & Args & L & B & Call & K & Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(YlG _ _ _ _ At),C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yalb en z a b c d _ eq_refl Call)as ->;pose proof(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)en z _(eq_trans(YlG _ _ _ _ At)C)Call)as Data end.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' & pc' & ls' & rt' & w' & z' & last' & A' & L' & B' & R' & Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as <-.
rewrite LocalLook in L';injection L' as <- <- <-;rewrite Call in B';injection B' as <- <-;rewrite Rest in R';injection R' as <-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem YfVO {F} op(s t:state 64 F)a b c d i j k l rv:
(op=244 \/op=250) ->code s=Yi ->
FLOOKUP(locals s)(strlit "out_start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(YiK i j k l) ->
evaluate(YapX op,s)=(Some(panSem.Return rv),t) ->
exists site last,reached(YapX op)s(Y2l(YnY op))site /\
Ya site(strlit "os")(Yhb a b c d) /\Ya site(strlit "osz")(Yhb i j k l) /\
evaluate(Y2l(YnY op),site)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
(forall ev,YD s ev ->YD site ev /\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(YgP _ _ _ _(after_expansion_converts op Op)_ _ _ _ _(reached_root _ s)Run)as(u & z & Path & At & Keys & E).
destruct(Yjy _ _ _ _ _ Path _ _ E)as(endc & Outer & Ez);rewrite Run in Outer;injection Outer as <-.
destruct(YgV7 _ _ u z "os" "out_start" _ a b c d rv C At(eq_trans(Keys(strlit "out_start")ltac:(cbn;auto))Off)E)as(v & z' & Av & Dv & Lv & E' & Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(YiK i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys(strlit "out_size")ltac:(cbn;auto))Size)).
destruct(YgV7 _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site & last & Visit & Ds & Ls & End & Elast).
exists site,last;split;[exact Visit|];split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(YfW _ _ _ _ _ Path)as(finish & Prefix & Df).
destruct(YjYj op s finish ev Op C Active Prefix)as(Act & Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold YD;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End QcHB.

Module QbKd.
Import QzG Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx Qgx Qy8 QaM Qbp Ql4.
Import QbON QWy Qci Qbu QJ QOU Qa2 QbV Qbw ProtectedGlobal Qjb QXc Qaa Qab Qce Qah QcK Qa7.
Import Qb3B QTa QjR.
Import QciT Qb3C QrS Qgg Qb2b QhS Qdr Qwn Qa8.
Import QaMl QTA QO9 QkZ.
Import QcHB.
Import QbA QbYa.
Lemma Yf3b {F} op(s:state 64 F)vs pc ls rt off size:
(op=244 \/op=250) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(fst(Yj9(YnY op)))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=Yh guestFn_generic_call /\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YcPF;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YcPF;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold YbHr in Types.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
injection Look as <- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End QbKd.

Module QcaE.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QeA.
Import QbB.
Import QQ Qaw QbP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QbB.
Import QaP.
Import Qbz Qax Qdb Qdy QaZ Qbi.

Import QKt QG2 Qj3 Qgx.
Definition Ybr7(p:prog 64):bool:=match p with
|Dec k _(Var Global g) (Seq(panLang.Call _ f _) (Dec m _ _ _)) =>
bool_decide(k=strlit "empty") && bool_decide(g=strlit "evm_empty") && bool_decide(f=strlit "set_retdata") && bool_decide(m=strlit "msg")
|_=>false end.
Definition YbLs f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit
["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic(p:prog 64):bool:=negb(Ybr7 p) &&
match p with
|Seq a b=>excludes_site Ybr7 YbLs a &&unique_generic b
|Dec _ _ _ b=>unique_generic b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call")then excludes_site Ybr7 YbLs b
else YbLs f && unique_generic b
|_=>false end.
Example generic_checks:
forallb(YaE Ybr7 YbLs)(functions guestAst)=true /\
(match Ybm with Dec _ _ _ b=>excludes_site Ybr7 YbLs b|_=>false end)=true /\
unique_generic(Yh guestFn_op_staticcall)=true /\
unique_generic(Yh guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma Ydxt {F} p(s t:state 64 F):
code s=Yi ->excludes_site Ybr7 YbLs p=true ->
reached p s Ybm t ->False.
Proof.
intros C X R;pose proof(YaT _ _(proj1 generic_checks)_ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma YjMJ {F}(s t:state 64 F):code s=Yi ->reached Ybm s Ybm t ->s=t.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(p & u & Step & More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(Ydxt _ _ _(Ye5 _ _ _ _ C Step) (proj1(proj2 generic_checks))More).
Qed.
Local Opaque Ybm.
Lemma YcRQ {F} p(s t:state 64 F):
Ybr7 p=false ->reached p s Ybm t ->
exists q u,child_run p s q u /\reached q u Ybm t.
Proof.
assert(M:Ybr7 Ybm=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(Ya5 _ _ _ _ R)as[(-> & _)|E];[congruence|exact E].
Qed.

Lemma Yf26 {F} k sh args b(s t:state 64 F):
code s=Yi ->excludes_site Ybr7 YbLs b=true ->
reached(DecCall k sh(strlit "generic_call")args b)s Ybm t ->
exists ls rt,QJ.entry_call s(strlit "generic_call")args Ybm ls rt /\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(YcRQ(DecCall k sh(strlit "generic_call")args b)_ _ eq_refl R)as(q & u & Step & More).
pose proof(Ye5 _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ ?body _ _ |- _=>
assert(Eq:body=Ybm)by(destruct E as(vs & _ & L & _);rewrite C in L;exact(YajO _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(YjMJ _ _ Cu More)].
- exfalso;exact(Ydxt _ _ _ Cu X More).
Qed.

Lemma Yf27 {F} k sh f args b(s t:state 64 F):
code s=Yi ->YbLs f=true ->
reached(DecCall k sh f args b)s Ybm t ->
exists body ls rt v z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
reached b(set_var k v(set_locals(locals s)z))Ybm t.
Proof.
intros C Fok R;destruct(YcRQ(DecCall k sh f args b)_ _ eq_refl R)as(q & u & Step & More).
pose proof(Ye5 _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply Ydxt;[exact Cu| |exact More].
eapply Yeh;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.

Theorem YlFN {F} p:forall(s a b:state 64 F),code s=Yi ->unique_generic p=true ->
reached p s Ybm a ->reached p s Ybm b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;
apply negb_true_iff in Off.
- destruct(YcRQ _ _ _ Off R)as(q & u & Step & More).
destruct(YcRQ _ _ _ Off S)as(q' & u' & Step' & More').
pose proof(Ye5 _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _ |- _=>rewrite E in E';injection E' as <-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 Ybm z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u Ybm z).
{ intros z Z;destruct(YcRQ _ _ _ Off Z)as(q & u & Step & More);inversion Step;subst.
- exfalso;exact(Ydxt _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u & E & M);destruct(Next _ S)as(w & E' & M').
rewrite E in E';injection E' as <-;exact(IHp2 u x y(eq_trans(evaluate_code_invariant _ _ _ _ E)C)T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+ apply bool_decide_spec in B;subst.
destruct(Yf26 _ _ _ _ _ _ C H R)as(ls & rt & E & ->).
destruct(Yf26 _ _ _ _ _ _ C H S)as(ls' & rt' & E' & ->).
destruct(YdtK _ _ _ _ _ _ _ _ _ E E')as(_ & <- & _);reflexivity.
+ apply andb_true_iff in H as[X T].
destruct(Yf27 _ _ _ _ _ _ _ C X R)as(d & ls1 & rt1 & v1 & z & E & A & M).
destruct(Yf27 _ _ _ _ _ _ _ C X S)as(d' & ls2 & rt2 & v2 & z' & E' & A' & M').
destruct(YdtK _ _ _ _ _ _ _ _ _ E E')as(<- & <- & _).
rewrite A in A';injection A' as <- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
Qed.

Corollary YeU6 {F} op(s x y:state 64 F):
op=244 \/op=250 ->code s=Yi ->
reached(Yh(Yaz op))s Ybm x ->
reached(Yh(Yaz op))s Ybm y ->x=y.
Proof.
intros O C;apply(YlFN(Yh(Yaz op))s x y);[exact C|].
destruct generic_checks as(_ & _ & S & D);destruct O as[->| ->];[exact D|exact S].
Qed.
End QcaE.

Module Qc0i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbzG QcaB QaYT QmJ QY QT Qah QcHB QhS Qce Qap QaE Qgx QbKd QbQ QaM QQ QjR Qab QaMl QbYa QcaE QJ QbA QkZ Qb3C QciT Qa8 Qaa Qob QN Qj3 Qaw Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.

Lemma YgJT {F} op(s t entry:state 64 F)ev rv:
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->
Yab s ev ->Y7 s ->YdU s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))s Ybm entry ->
(forall z,evaluate(Ydjn(Yh(Yaz op)),s)=(None,z) ->
YD z ev /\Yj z ev 32=Yj s ev 32) ->
Y8o entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(Yub s ev Buf Arena(Range ev Ev))as(Len & Gas & Cap & Al & Roof).
set(cur:=Y8(memory s)ev 32)in *.
set(gas:=Y8(memory s)ev 64)in *.
destruct(YkP7 op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q & paid & endc & a & b & c & d & i & j & k & l & fee & delta & At & Off & Size & Pay & X & Body & OuterExit & Args & Ep & Lp & Fee & Limit & Capped & Fits).
destruct(YgzG op paid endc rv fee delta Op(eq_trans(YlG _ _ _ _ Pay)(proj1 M))X Body)
as(site & en & closed & next & last & result & Site & Slots & Visit & Arg & Expand & After & Data & Loc & Tail & InnerExit & finish & Prefix & Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(YiGs op s site paid finish en _ Op(proj1 M)Pay Site eq_refl Prefix Snapshot)as(z & Cut & View).
destruct(Watch z Cut)as(A & Cell).
destruct(YdDw z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active & L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ye1v en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YD next ev).
{ unfold YD;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(YcX,en) (eq_trans(YlG _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(YiK a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(YiK i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(YfVO op next last a b c d i j k l rv Op(eq_trans(YlG _ _ _ _ Later)(proj1 M))O0 Z0 Tail)
as(site & fin & Visit & O & Z & E & Middle & Frame).
pose proof(Yn _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:Y2l(YnY op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(YnY op)))(snd(Yj9(YnY op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & started & final & z1 & Args & Look & Entry & Body & _ & TailRun).
pose proof Look as LocalLook.
rewrite(YlG _ _ _ _ Site),(proj1 M)in Look.
destruct(Yf3b op site vs pc ls rt _ _ Op O Z Args Look)as(-> & Foff & Fsize).
pose proof(YeU6 op s _ entry Op(proj1 M)Entry R)as Back.
rewrite <-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act & Keep).
assert(Same:Yj site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite Keep;[exact Length|intro Eq;apply Qa7.Ydg in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }

change(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n(theWord(Yj site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qc0i.

Module QbOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QbpA QaeS Qpx QblF Qbgj QaIP QUK Qvg Q8y QdA Qas QY QT Qb8 Qan QaK Qa1 Qap QaE Qgx Qaj QuH QaD Qpb Qbr QQ QbS Qbp Qab Qai QJ Qac QkZ Qaa QN QG Qaz Qaw Qa7.
Import Q8M Qkl QbX7 Qbgk QWp Qa9G Q8N Qeu Quw Qcc QpG Qf7.
Import Q5W QaMZ QaIQ Qug Quj.
Import QcaB Qc0h Qc0i QaYT QaG0 QaVm Qj3 QbQ BBCopy Qad.
Import QSD.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YeEr(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=244 \/op=250) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
YBf bs tx msg fence first pre /\
Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(Yh(Yaz op))h Ybm en ->
Yn5 en ev rec ->YaTV en t ev rec tail root stack ->YaS3 en t ev rec tail) /\
(forall en t rv,YdU h ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))h Ybm en ->Y8o en ev)) /\
(forall t,YbRh pre t bs tx msg fence first ->YBf bs tx msg fence first t).

Lemma YgLU input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->YBf bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->YeEr(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YaYx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ya7H(dec_clock x)bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(Yaz op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>Yb8j input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(YeVi(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre(Yaz op)r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))
as((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YcqU(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+ destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+ split.
* intros en t R Log Entry.
exact(Ydm2 input ctxt s0 k en t ev rec tail root stack D
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
* intros en t rv Range Body R.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YD h ev)by(change(YD(Yl h)ev);now rewrite H).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);now rewrite H).
assert(Gh:Y7 h)by(change(Y7(Yl h));now rewrite H).
refine(YgJT op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(YghX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h z(Yaz op)None ev rec kb Kind Origin H Cut Logic.I
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup
(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ & LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yj;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(Ye7c(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QbOO.

Module QbzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG0 QT Qax Qcu QbO QQ QfC Qab Qf1 QaS Qcm Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.


Example start_heap_checks:
YjK[] (Yh guestFn_frame_start)=true /\
YhO(Yh guestFn_frame_start)=true /\
excludes_site YlV Yl9(Yh guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ybo6(s t:S)ev rec tail root stack hp stop:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Yo t stop ->
YaTV s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End(entry & last & child & cr & cm & out & At & Run & Back & _ & _ &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & _).
assert(Start:YaG(w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans(Keys _(or_introl eq_refl))H)|lia]. }
destruct start_heap_checks as(A & B & C).
destruct(Yhk _ entry last _ out(proj1(path_mapped _ _ _ _ M At))
A B C Start Run)as(top & Ptr & Bound).
unfold Yo in End;rewrite(f_equal snd Back:globals t=globals last),Ptr in End.
injection End as <-;lia.
Qed.
End QbzH.

Module Qc0j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QIQ Qbrp Qb9 Quw QaPa QZ Qnq QQd QdL Qgf Qaq QaO Qad Qeu QaT Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YkAb(s:S) (bs tx msg hp:word 64):
w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
YbT s tx ->
forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p[->|(spec & Kind & [->|(h & r & b & n & H & Slot & Row & Seg & Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_ & _ & _ & _ & _ & _ & _ & _ & (pos & next & live & slots & Lay & _)) & _).
pose proof(YcVW _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L & _).
unfold YA in Cell;lia.
Qed.

Lemma Ylr8(s t:S)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YfO s tx ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YmC s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(YzW s bs pl rows n bo arr tx log builder msg fence first Ix)
as(h & old & fresh & warm & L & _).
pose proof L as(Ptr & _ & _ & BT & TF & FM & Top & FH & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- refine(YXT s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a(YHe s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+ intros i I;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ refine(proj2(YaYT s t tx msg hp stop H P(proj1 Span)D B _)Marks).
intros a W;exact(Keep a(YkAb s bs tx msg hp BT ltac:(lia)ltac:(lia)Fields a W)
(Ybxf s tx msg hp H ltac:(lia)ltac:(lia)a W)).
Qed.
End Qc0j.

Module QcHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QIQ QaG0 QbzH Qc0j Quw QY QT Qap QaE QQ Qgf Qab Qa6F QkT QJ Qag QN Qj3 Qad Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yfai(en t:S) (bs:word 64):Prop:=
exists entry last child cm cr out a hp,
reached Ybm en(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\
Yx t=Yx last /\YD entry child /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yj entry child 112=panSem.Word cm /\YiL entry cm /\
~YgJ3 entry cm /\Yo entry hp /\w2n hp<=scratchStart /\
w2n bs<=w2n a /\w2n a+8<=w2n hp /\memory last a<>memory entry a /\
FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).

Lemma YfBu(pre en t:S)bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:
mapped en ->Yx pre=Yx en ->memaddrs t=memaddrs pre ->be t=be pre ->
Yee pre bs pl rows n bo arr tx log builder msg fence first ->
YbT pre tx ->YfO pre tx ->
Yee t bs pl rows n bo arr tx log builder msg fence first ->
YaTV en t ev rec tail root stack ->~YmC pre t bs tx msg fence first ->
Yfai en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp & _ & _ & _ & H & _ & Hi & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 End))as(stop & _ & _ & _ & P & Al & Max & _ & _ & _ & _ & _ & Bs' & Ts' & _).
assert(He:Yo en hp)by(unfold Yo;rewrite <-(f_equal snd E:globals pre=globals en);exact H).
pose proof(Ybo6 en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry & last & child & cr & cm & out & At & Run & Back & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a /\w2n a+8<=w2n hp /\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(Ylr8 pre t bs pl rows n bo arr tx log builder msg fence first hp stop
Ix Fields Marks H P Al(conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts))D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a & A & Hole & Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_ & addr & Slot & Miss);apply Diff.
pose proof(YgJ7 entry last child cm addr out(path_mapped _ _ _ _ M At)
Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans(Keys _(or_introl eq_refl))He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite(Keys _(or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End QcHC.

Module Qc0k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QIQ QaG0 QbzH Qc0j Quw QY QT Qap QaE QQ Qgf Qab Qa6F QkT QJ Qag QN Qj3 Qad Qeu.
Import QcHC Qbws Qbga QbK QcK QG Qaj Qaa QbA Qgx QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhaC input ctxt s0 k op h en t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh(Yaz op))h ->
(op=244 \/op=250) ->
reached(Yh(Yaz op))h Ybm en ->
~Yfai en t bs.
Proof.
intros D Site Op Path(entry & last & child & cm & cr & out & a & hp & At & Run & _ &
Active & Cur & Fr & Lo & Gap & Ptr & Q & _ & Hp & Hi & Above & Below & Diff & Name).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YeAJ input ctxt s0 k(Yaz op)h entry child bs hp a
D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yb7w entry last child cr out a(path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc0k.

Module Qb3D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa8r QT QU QabB QaK Qa1 Qca Qak Qgx Qaof QQ Qbp QaH QcO QJ Qac QiU QN Qay.
Import QaG0 Qkv Qcc QY Qab QaVl Q5W Qb8 Qaw Qaa QaMZ QbOO Qa4n Qa9G Qb3z QkZ Qj3 QoB QCD Qbr Qag.
Import QbTc QaE.
Import QIQ QaVm QhR QaYT BBCopy Qlo.
Import QcHC QNK Qgf Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




 
Definition switch_gap bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=
let body:=Yh(Yaz op)in
YBf bs tx msg fence first h /\~YBf bs tx msg fence first t /\
((op=244 \/op=250) ->
exists value pre en mid,r=Some(panSem.Return value) /\
evaluate(YdN body,h)=(None,pre) /\Yx pre=Yx en /\
reached body h Ybm en /\YlW en /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl y=Yl mid /\Ya7n bs tx msg fence first en /\
~YBf bs tx msg fence first mid /\~YbRh pre mid bs tx msg fence first /\
exists ev rec tail root stack pm,Yj en ev 112=panSem.Word pm /\YbwL en ev pm /\
Yaw en ev rec /\YaK pre ev rec tail /\
YaTV en mid ev rec tail root stack /\
YaS3 en mid ev rec tail /\Y8o en ev /\
~YmC pre mid bs tx msg fence first /\YpH mid /\Yfai en mid bs).

Lemma Yjqk(origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yln origin ->Yl s=Yl origin ->
Yee y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->(forall en,reached YU s Ybm en ->Y7 en) ->
YeEr bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(Ydyh bs tx msg fence first y) ->
Yxq s y(switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(YdN(Yh(Yaz(w2n b))),h)=(result,pre) ->
YaU result ->Ya7n bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)
as(ev & rec & Fr & Sep & _ & Stack & _ & _ & _ & New & _).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v & Ret & pre & en & mid & flag & Pre & Data & R & Call & Recipient & Args & Loss)|
(exn & _ & [(Early & Fail)|(pre & en & mid & Pre & _ & _ & _ & _ & _ & Fail)])].
- destruct Loss as[Fail|(-> & Eq & Good & Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)
as(ev & rec & Fr & Sep & Stack0 & Stack & Slot & _ & _ & Prior & Log & (tail & root & stack & Chain & Nest & (hp & Hp & Tx & Msg & Hi & IxPre & OrderPre & Marks) & Start & Room) & Recover).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R))as Here.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(YaYF en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)
Fr Sep St L Args Call)as Push.
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(YaTW en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here)
(Arenas en Here)Fr Sep St L Push)as Entry.
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good(conj Lost(conj(fun Sw=>Lost(Recover mid Sw))_)))))))))).
assert(Ev:YD h ev).
{ change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm & Ptr & To).
assert(Pm:Yj en ev 112=panSem.Word pm).
{ unfold Yj in Slot,Ptr |- *;rewrite <-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YpZ origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~YmC pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(Ykos pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep
(proj1(proj1 Good)ev(proj1(proj1 St)))Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(D1 & _ & B1 & _).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbg.reached_byte_order _ _ _ _ R). }
split.
+ exact(YkmT pre en mid ev rec tail root stack bs tx msg fence first hp
(path_mapped _ _ _ _ M Here)Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+ exact(YfBu pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks
(YJR y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.

Import Qc0k QG.

Definition remaining_launch bs tx msg fence first y op h t r :=
(op=240 \/op=245 \/op=241 \/op=242) /\Ydyh bs tx msg fence first y op h t r.

Lemma YiE4 input ctxt s0 k(s y:S)bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YU s ->
Yxq s y(switch_gap bs tx msg fence first y) ->
Yxq s y(remaining_launch bs tx msg fence first y).
Proof.
intros D Iter(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad & Gap) & End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v & pre & en & mid & _ & _ & _ & R & _ & _ & _ & _ & _ & _ &
ev & rec & tail & root & stack & pm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Change).
exact(YhaC input ctxt s0 k(w2n b)h en mid bs D
(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path))Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _(NotQuiet Q)).
Qed.
End Qb3D.

Module QciW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbpD QbwN QbzF Qa9G QaXW Qpx Qc0g QcHA Qb3z Qxq QT QaK Qbg Qbu QLv QFp QQu QaM QQ Qbp Qab QJ Qac Qag QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(YBf bs tx msg fence first).
Local Abbreviation Ready:=(Ya7n bs tx msg fence first).

Definition YgzN(f:decl 64) (h t:S) (r:option(result 64)):Prop:=
let body:=Yh f in let prefix:=before_mark YbU body in
(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path YbU target u body h /\
Yx pre=Yx u /\Ready u /\YbLF f h u t ev r)).

Lemma Yj3i(start h t y:S)f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(Yh f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(Yve,z)=(None,v) /\Yl y=Yl v)) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(Yh f)h Ybm en ->Y7 en) ->
~L t ->~L y ->YgzN f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(Yard h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Exec & Data & Path & At & Bind & Exit & _)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YeSy bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~Yvh ev rec u last).
{ intro W;apply Bad.
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- exact(Yc4V start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(YvY ev rec u last y W(YIL ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(YgAA start y bs pl rows n bo arr tx log buf address msg fence first lo Post
u last z v ev rec ex(YP _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(YbLF f h u last ev r)as(en & mid & val & Eq & Reach & A & G & Gen & E & Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No YAF Yum r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No Yyd cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.

Import Qb3D Qa4n Qgx Qa1 Qaa.

Definition YgAe bs tx msg fence first y op h t r:=
remaining_launch bs tx msg fence first y op h t r /\
((op=241 \/op=242) ->YgzN bs tx msg fence first(Yaz op)h t r).

Lemma Yj3Y(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU s Ybm en ->Y7 en) ->
~YBf bs tx msg fence first y ->
Yxq s y(remaining_launch bs tx msg fence first y) ->
Yxq s y(YgAe bs tx msg fence first y).
Proof.
intros M Post Arena Bad(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Gap & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(Yn _ _ _ _ _ _ Site Path)as At.
refine(Yj3i bs tx msg fence first start h t y(Yaz(w2n b))r pl rows n bo arr log buf address lo
_(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(Yn _ _ _ _ _ _ At R))
(proj1(proj2(proj2 Gap)))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End QciW.

Module QcaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QaG0 Qbt8 Qa9G Quj Qug Q5W QbwM Qpx QcHy Qbrz Qaf6 QWp QarQ QciQ QSD QbpC QaIP Q8N Qvg Q8y QaMZ Quw QdA Qas Qxq QY QT Qb8 Qan QaK Qa1 Qap Qcc Qbu QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai QJ Qac Qaa QN QG Qaz Qad Qeu Qaw.
Import QdY QbKb QcaC QbGO QaMl BBCopy QaM QbQ.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdKW(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(before_mark YbU(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
YBf bs tx msg fence first pre /\
(YevT h pre ev /\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path YbU target u(Yh(Yaz op))h ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
Ya67 u ev) /\
(forall t,YbRh pre t bs tx msg fence first ->YBf bs tx msg fence first t).

Lemma YgL5 input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->YBf bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
(forall h,Yl h=Yl x ->YdU h) ->YdKW(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs Range
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YkA2(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(Yj3B(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YcqU(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(YcWI(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)))). }
split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(YePA op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yab(Yl h)ev);rewrite H;exact Buf.
- change(Y7(Yl h));rewrite H;exact Arena.
- intros next;exact(YeE2 op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(Ye7c(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QcaF.

Module QcaG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaG0 QaVl QaIN Q5W QTX QY QT Qb8 Qap Qcc QaE QQ QbS Qkv Qai QkG QdW QJ QaW Qac Qag Qaa QN QdY QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma Yj3W(pre en mid:S)ev rec tail root stack:
mapped en ->Y7 en ->Yx en=Yx pre ->
YG ev ->w2n rec+104<=w2n ev ->Yaw pre ev rec ->
YaK pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yn5 pre ev rec ->Ya5L en ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Ych4 false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yei pre en ev rec Data Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YfC0 false en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(Yb7K false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.

Lemma YgAt input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->YdY0 false entry child cr msg ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall a,w2n cr<=w2n a ->Yw2 en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows & Order & _)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaN _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(Ygri input ctxt s0 k lower en r last child msg D U P
(Yn _ _ _ _ _ _ At R)Body ltac:(lia)_ Fr _ _ a ltac:(lia)_).
- change(YD(Yl en)child);now rewrite F.
- change(Yj(Yl en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
Tables & Journal & From & To & A & B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+ exact(Yeb entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)F)
(f_equal memaddrs F)(f_equal be F)Tables).
+ unfold Yj;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End QcaG.

Module QblG.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import Qa4d Qch5 QXv QaE QZ Qc5 QtL Qd7 Qsu Qqq Qko QeV Qah.
Import lemmas.

Theorem YgzE input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->YD p ev ->
YG ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) ->
(forall site caller actual,reached prologue p site caller ->YJ site(strlit "emit_transfer_log")actual ->
YgE caller ev floor) ->
reached prologue p q x ->YJ q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->YnE addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(YN _ _ C _ _ Root)as Cp.
refine(YeAZ input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YN _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcG u t _ _ _ _ _ r Cu ProofBatch0083.Qsu.append_quiet Entry Run Flow)as(value & ->).
destruct(YeTJ p u site xs Cp Visit Called)as(pr & caller & actual & locs & sh & Before & _ & Call & E & Inner).
set(en:=set_locals locs(dec_clock caller))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:YgE en ev floor)by exact(Live pr caller actual Before Call).
destruct(Ydtf input ctxt s0 k en u site xs ev floor D C(Yn _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)
as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
destruct(ProofBatch0083.Qsu.YeaH p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydi u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.Qa4d.decl eq_refl eq_refl)as(w & -> & Read & Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(Ydi u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.Qa4d.decl eq_refl eq_refl)as(log & _ & _ & Log).
apply(YcfH(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.

Import Qac QbZ.
Import QaV Qj7 Qa3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q41 QZ4 QXv Qv5 QdW Qko Qap QZ QG Qaf QJ Qao Qaa QkG QaE QN QT QQ Qbv.

 
Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst = Some s0 ->
let start := set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child -> YG child -> YgE p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> scratchStart <= w2n a ->
(w2n a <= w2n floor \/ w2n child <= w2n a) ->
evaluate(prologue,p) = (outcome,z) -> Yaf outcome -> lower <= clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
forall w, (w=a \/ w2n floor < w2n w) -> memory y w = memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
memory y a = memory x a) ->
memory z a = memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code : code start = Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter : forall site x args,reached prologue p site x ->
YJ site(strlit "emit_transfer_log")args -> YgE x child floor).
{ intros site x args At Call.
apply(YtZ p x child floor Record Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YgHq p z a lower outcome(YN _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YFt,YbMz in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W | [W | [W | W]]];try discriminate W;
apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
- exact(YgzE input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End QblG.

Module QctY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaG0 QRE Q5W QaYT Qbt7 QaIQ QaMZ QY QT Qeq QpG Qia QZ Qap Qcc QaE Qaj QaL QbK QagX QQ Qab QkT QJ Qac Qaa QN QG Qbrn QmS Qjp Qj3 QIK Qa7.
Import QcaG QblG Qj7 QbU QbF Qai QdW QkG QaVe Qay QlK QU Qah Qce Qcr QhN QaNn Qo6 Qaf Qao.
Import QaV QbZ QaVm Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yj4H input ctxt s0 k lower(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YdY0 false s child cr msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMr child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
Yaop child a ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YN _ _(proj1 M)_ _ Rp).
assert(Even:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(YgE(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(YgAt input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yb1j input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(YZQ a Above)Eval Good). }
assert(Watch:forall a,YMr child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia. }
refine(YYN s t child cr a out M Em Ev Cur Fr Gap _
(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Y8i child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YSA;[exact(Y8i child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Ybzw s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(YYN s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(YYN s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.

Theorem Yj2Q input ctxt s0 k lower(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached QG.entry_call(set_clock k s0)Ybm s ->
YG ev ->w2n rec+104<=w2n ev ->Yn5 s ev rec ->
Ych4 false s t ev rec tail root stack ->YaS3 s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(Yj4H input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E & C & Keep & Extra & Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YMr child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Yo4 entry t child cr _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))Same).
- split.
+ refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ split.
* refine(YbaM s entry t ev rec Up _).
apply(Yb3L entry t ev rec rec Fr0 Sep(N.le_refl _) (YQE _ _ _ _ Up Log)).
intros a H _;apply High;lia.
* split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i & I & ->)|(i & I & ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+ apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End QctY.

Module QctZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIN Qbt8 QbS6 Qa4n Qa9G Q8v QciW QcaF Qb3z Qb3D QaMZ Qxq QT Qbu QaE Qgx QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3.
Import Q5W QctY QcaG QaVm QaG0 Qai Qaw Qa1 QG QaW Qcc QY Qb8.
Import QbGO QaYT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition Yfnq bs tx msg fence first y op(h t:S)r:Prop:=
let body:=Yh(Yaz op)in
remaining_launch bs tx msg fence first y op h t r /\
((op=241 \/op=242) ->
exists pre u target ev en mid value,
evaluate(before_mark YbU body,h)=(None,pre) /\
caller_path YbU target u body h /\Yx pre=Yx u /\
Ya7n bs tx msg fence first u /\r=Some(panSem.Return value) /\
reached body h Ybm en /\YD en ev /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid /\Yl y=Yl mid /\
YDt u en /\(Ya67 u ev ->Y8o en ev) /\Ya5L en /\
(exists rec tail root stack,YaK pre ev rec tail /\
Ych4 false en mid ev rec tail root stack /\YaS3 en mid ev rec tail) /\
~YbRh pre mid bs tx msg fence first).

Lemma Yhw0 input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YU s ->
lower<=clock(snd(evaluate(YU,s))) ->
(forall en,reached YU s Ybm en ->Y7 en) ->
mapped s ->YdKW bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(YgAe bs tx msg fence first y) ->
Yxq s y(Yfnq bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex & Early & Bad)|(pre & Exec & Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)
as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Now & _);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(ev & rec & Fr & Sep & Old & Stack & _ & _ & _ & Now & (Input & _) & Log & (tail & root & stack & Chain & Nest & _) & _ & Recover).
destruct Cases as[NotReady|(u & target & e & Origin & Data & Ready & en & mid & value &
Ret & Reach & Act & Eq & Gen & Out & Addresses & Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yl y=Yl mid).
{ destruct End as[(v & _ & F)|(ex & z & v & Err & _)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq
(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:Ya5L en).
{ refine(Yf5v _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(Yf2D h pre u ev(Yaz(w2n b))target _(path_mapped _ _ _ _ M
(Yn _ _ _ _ _ _ Site Path))Fr _ Origin Input).
+ destruct Op as[->| ->];[now left|now right].
+ change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yx en=Yx pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YD en ev).
{ unfold YD;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YD in Act,A;rewrite A in Act;injection Act as <-.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(Yj3W pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)
Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaN _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(Yj2Q input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)
Gen(Yn _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold Yn5,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(Yb2n bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End QctZ.

Module QcHD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qma QaVm QaG0 Qa9G QaYT Qaf6 QbTc Qc0d QKJ Qb9 QaIQ QaMZ Quw QY Qwg QZ Qap Qcc QQ Qab Qag Qov QmP QN Qlo Qad.
Import QIQ QaIN QSD QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yj4M(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:
Yx pre=Yx en ->YaK pre ev rec tail ->
YjB bs pl rows n bo arr tx log buf msg fence first pre ->Ya5L en ->
YaS3 en t ev rec tail ->Y8o en ev ->
YmC pre t bs tx msg fence first ->YbRh pre t bs tx msg fence first.
Proof.
intros Data Chain Tables
(bs' & pl' & rows' & n' & bo' & arr' & tx' & log' & builder & anchor & fence' & first' &
sender & recipient & Index & Journal & From & To & _ & Key)
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits(Pres & Msg & Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(proj1 Index)as(hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Other & _).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YzL,YoX,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite Yq by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End QcHD.

Module QaP0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah QZ Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad Qbo QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
Lemma Yj28(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->Ya5L en ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YmC pre entry bs tx msg fence first /\
Ybu entry bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,Yj entry cm 16=panSem.Word sender /\Yj entry cm 32=panSem.Word recipient /\
YcL bs sender /\YcL bs recipient.
Proof.
intros M E D B Reach Keys Low Args
(bs' & pl' & rows' & n' & bo' & arr' & tx' & log' & builder' & anchor & fence' & first' &
sender & recipient & Index & _ & From & To & A & C)
(R & Ix & Fld & Links)J.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
destruct(proj1 Index)as(hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Other & _).
rewrite <-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(YrL pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yiz pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[QaT.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ assert(Q:keeps_key(strlit "journal")Ydm Ybm=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+ destruct(Args sender recipient From To)as(Snd & Rec).
exists sender,recipient;auto.
Qed.
End QaP0.

Module QaP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QIQ QcZQ QcZP QTX QNR Qht QeH QY QT Qah Qau Qc5 QZ Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qaa QN Qaq QdY QG Qaz Qby QaT.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YjLO input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
YcL bs sender ->YcL bs recipient ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybu t bs pl rows n bo arr tx log builder anchor fence first /\
YmC en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
destruct(YfIC input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables & Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(YCu en m t block tx anchor fence first Pre Cov)owns R)).
- split.
+ intros i I.
assert(Cell:YA anchor 176(anchor+n2w i)%w).
{ unfold YA;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yj;rewrite <-(f_equal fst Same:memory m=memory en).
exact(proj2(YgaV input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Cell)).
+ destruct Tables as(_ & _ & _ & Fields).
split;apply Fields;cbn[QaT.tx_rows List.In];tauto.
Qed.
End QaP1.

Module QMx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah QZ Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad Qbo QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Definition YwT(x:S):Prop:=Tables x /\Heap x.

Lemma YNk(x y:S):
Yl y=Yl x ->YwT x ->YwT y.
Proof.
intros E(Tx & R & K & Links).
pose proof(Yeb x y _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ya1 x y _ _ _ _ _ E owns(R owns Init)).
- split.
+ intros i I;unfold Yj;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[QaT.tx_rows List.In];tauto.
Qed.

Lemma Yj4b input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->Ya5L en ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
YwT p /\
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YwT t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yj28 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(YjLO input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)A C site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt & Rt & Kt & Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End QMx.

Module QaM0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Lemma YcuZ(x y:S)hp stop:
Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros((R & Ix & Fld & Links) & Own & K & _)Frame.
pose proof(YrL x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(YsX x y _ _ _ _ _ _ _ _(Own owns Init)Frame).
- split.
+ intros i I;rewrite <-(K i I).
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Size & High & _).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply W;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[QaT.tx_rows List.In];tauto.
Qed.

Lemma YcuW input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YcuZ x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End QaM0.

Module Qbcg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import Qel QfF QmS QhH Qaer QwQ QaM0 QbK QeO Qce QcW QJ5 Qaf QbF Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Lemma Ycu4(x y:S)ev rec:
Ready x ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YahX ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,Yen ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
refine(YcuZ pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yc1d(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Ready z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YNk pre bs pl rows n bo arr tx log builder msg fence first z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YNk pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(Ycu4 st u ev rec(YNk pre bs pl rows n bo arr tx log builder msg fence first z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(YNk pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
refine(Ycu4 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qbcg.

Module QaNs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma YbMx:Yd9 YFt prologue=true.
Proof. vm_compute;reflexivity. Qed.

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Lemma YaPV(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YcuZ pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold Yo;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.

Lemma Yc07 input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
Ready p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ready t) ->
(forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Ready site(strlit "run_precompile")args) ->
Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
refine(YtX prologue p Ready YaPV YFt _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YcuW pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F
(YNk pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl Prev)Body).
Qed.
End Prologue.
End QaNs.

Module Qa08.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import Qae Qbb QaVX QdL Qnq QaO Qng Qeu Qbm Qaq Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Lemma YgzQ(x y:S)hp stop:
Ready x ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros(((h & old & fresh & warm & L) & Ix & Fld & Links) & Own & K & _)
H P Al Span BG TG D B Keep.
pose proof L as(Ptr & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(C:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a A;exact(Keep a(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory y a=memory x a).
{ intros a A;apply C;exact(YcW5 bs tx msg old fresh warm a A). }
pose proof(YbWo x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->YfH y tx spec).
{ intros spec I.
destruct(Links spec I)as(q & row & Q & Slot & Row).
unfold Yo in Q;rewrite H in Q;injection Q as <-.
destruct(Ybg x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(Field false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_ & Slt) & R).
exists stop,row;auto. }
split.
- split.
+ exists stop,old,fresh,warm;exact(Yqk x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+ split.
* destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false(Build_record_table 8 20 24 32)a L(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D B Cold)as(As & Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D B Cold)as(Bs & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
* split;[|exact Post].
apply(Yhg x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros owns R;exact(YXT x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+ split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite <-(K i I);apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End Qa08.

Module QaYU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qkw Qbq Qj3 Qaw QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaE QdN Qcj QD4 QcK QbA QZ.
Import Qac QoB.
Import Qlo Qaa Qag Qab QQ Qaj Qbga Qcf Qeg QaG QkT.

Import Qbt2 Q7H QaL QhN Qnp QtL QaV Qao Qhn QGS QaS Qaf Qad Qcr.


Import Qbdo Qan Qh7 QGH QbCY QHJ.
Local Opaque evaluate.
Import Qpj Qah.
Import QaSv.

Import Qcia Qbk Qba Qmv QaU.
Import Qa6T Qa6U QY0 QbU.
Import QbJN.
Import QbOd Qbw QxL Qx4.
Import QbOe QbOf.
Import QbXF QbOg.
Import QbOh Qb26 QpA.
Import Qb27 QbOi QHp.
Import QbOj QbXG QbGq.
Import QbOk QDm QcFP QbjG QaJO QcsD.
Import Qb9T.

Import Qbws Qfm QdW Qs2.

 
Theorem YcuV input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->
reached prologue s YgL head ->
YD head child -> YG child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(YgL,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qa6T.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Qfm.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ygbe input ctxt s0 k st D InitAt)as(base & Bs & Front & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YN _ _ C _ _ Root)as Code.
refine(Ybd5 head t r(Yij a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yc16 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcr.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcr.bodyof name=Qhn.bodyof name)by(unfold Qcr.bodyof,Qhn.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(Ycxp handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YgL)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV head h x pad)by exact RG.
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
destruct(YfPS input ctxt s0 k st _ head D InitAt ToHead)as(ws & digitBase & Ws & Bs' & Fit).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as <-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qbws.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in head actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(Ybxh head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- destruct(Ygbd input ctxt s0 k st D InitAt)as(headerBase & Bs' & hdr & Header & Limit).
rewrite Bs in Bs';injection Bs' as <-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QaYU.

Module QaPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import Qa08 QaYU QQN QhN QcA Qcu Qau QfE Qc8 Qth Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YaPU input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
sourceBase<=w2n bs ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop & End & Span).
assert(Range:Yf4 en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yad _ _ _ D)as Base.
assert(Pure:YhO YgL=true)by(vm_compute;reflexivity).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(YgL,en)Hit Pure _ _ Run(YZo r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YgzQ pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yao _ _(proj1 block_pointer_after_init)(YgL,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao _ _(proj1 message_transaction_pointer)(YgL,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(YcuV input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End QaPh.

Module QcHE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import Qel QfF QmS QhH Qaer QwQ QaM0 QbK QeO Qce QcW QJ5 Qaf QbF Qae.
Import Qbcg QaNs QaPh QaG0 QcaG QaW Qko Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).



Lemma Yj2O input ctxt s0 k lower(en t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
Ya5L en ->Ych4 false en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
apply(YaPV pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(Yc1d pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(Yj4b pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Yc07 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move
(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YgAt input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End QcHE.

Module QcHF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIN Qbt8 QbS6 Qa4n Qa9G Q8v QciW QcaF Qb3z Qb3D QaMZ Qxq QT Qbu QaE Qgx QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3.
Import Q5W QctY QcaG QaVm QaG0 Qai Qaw Qa1 QG QaW Qcc QY Qb8.
Import QctZ QcHD QIQ QaYT QSD Qad.
Import QbGO QcHE Qas Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition YgAE bs tx msg fence first y op(h t:S)r:Prop:=
(op=240 \/op=245) /\Ydyh bs tx msg fence first y op h t r.

Lemma Yj4n input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YU s ->
lower<=clock(snd(evaluate(YU,s))) ->
YdKW bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(Yfnq bs tx msg fence first y) ->
Yxq s y(YgAE bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre & u & target & ev & en & mid & value & Exec & Origin & Data & Ready &
Ret & Reach & Act & Eq & Gen & Out & Y & Addresses & Output & Rows & Switch & Bad).
destruct Switch as(rec & tail & root & stack & Chain & Entry & Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(e & c & _ & _ & _ & Stack & _ & _ & _ & _ & (_ & Indexed & Journal & Low) & _ &
(l & a & j & _ & _ & hp & _ & _ & _ & _ & Tables) & Bound & _).
assert(Same:e=ev).
{ assert(A:YD pre e)by exact(proj1(proj1 Stack)).
unfold YD in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(Yj2O pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P(Yn _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaN _ _ _ _ R))Low Indexed Journal
Rows Entry Dt Bt))as Heap.
apply Bad.
exact(Yj4M pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first
(eq_trans Data(eq_sym Eq))Chain Tables Rows Active(Output(Bound target u t value Origin Run))Heap).
Qed.
End QcHF.

Module Qc0l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIN Qbt8 QbS6 Qa4n Qa9G Q8v QciW QcaF Qb3z Qb3D QaMZ Qxq QT Qbu QaE Qgx QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3.
Import Q5W QctY QcaG QaVm QaG0 Qai Qaw Qa1 QG QaW Qcc QY Qb8.
Import QctZ QcHD QIQ QaYT QSD Qad.
Import QbGO QcHE Qas Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import QcHF Q0F.

Definition YfJU bs tx msg fence first op(h t:S)r:Prop:=
YBf bs tx msg fence first h /\~YBf bs tx msg fence first t /\
((op=240 /\creation_trace h t false r) \/ (op=245 /\creation_trace h t true r)).

Lemma Yigy(s y:S)bs tx msg fence first:
mapped s ->Yxq s y(YgAE bs tx msg fence first y) ->
Yxq s y(YfJU bs tx msg fence first).
Proof.
intros M(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Op & Good & Bad & _) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YO0 h t false r Mh Flow Run)).
- right;exact(conj Op(YO0 h t true r Mh Flow Run)).
Qed.
End Qc0l.

Module Qc0m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaIN Qbt8 QbS6 Qa4n Qa9G Q8v QciW QcaF Qb3z Qb3D QaMZ Qxq QT Qbu QaE Qgx QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3.
Import Q5W QctY QcaG QaVm QaG0 Qai Qaw Qa1 QG QaW Qcc QY Qb8.
Import QctZ QcHD QIQ QaYT QSD Qad.
Import QbGO QcHE Qas Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import QcHF Q0F.

Import QciU Qc0l QLy QUu Qca Qke Q7p QaM QaK Qa1.

Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition Ydo9(s h t:S)second r:Prop:=
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby(set_locals ls(dec_clock u)) /\
YZf u(set_locals ls(dec_clock u))mid t r /\
YdM6 bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.

Definition YfIZ(s:S)op(h t:S)r:Prop:=
YBf bs tx msg fence first h /\~YBf bs tx msg fence first t /\
((op=240 /\Ydo9 s h t false r) \/ (op=245 /\Ydo9 s h t true r)).

Lemma Ykr8(s y:S):
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(YfJU bs tx msg fence first) ->
Yxq s y(YfIZ s).
Proof.
intros Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
creation_trace h t second r ->Ydo9 s h t second r).
{ intros second Hit[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Origin & Enter & Root & Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Ok & _).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
End Qc0m.

Module Qc0n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZi QaJh QLy Q0F QciU Qc0m Qa4n Qa9G QVK Qke QbF QaE QUu QaM QQ Qbp Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(YdM6 bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YBf bs tx msg fence first).

Definition YdWe(s h t:S)second r:Prop:=
exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,YD pre ev ->Yg39 en mid ev bs o).

Lemma Yg4f(s h t:S)second r:
mapped h ->~Launch t ->
Ydo9 bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YdWe s h t second r.
Proof.
intros M Bad(pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yb2n bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;apply Bad;exact(Yb2n _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(Yk6K en mid ev msg bs o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Definition Yg4k(s:S)op(h t:S)r:Prop:=
Launch h /\~Launch t /\
((op=240 /\YdWe s h t false r) \/ (op=245 /\YdWe s h t true r)).

Lemma YktD(s y:S):
mapped s ->Yxq s y(YfIZ bs pl rows n bo arr tx log buf address msg fence first lo s) ->
Yxq s y(Yg4k s).
Proof.
intros M(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op & Trace)|(Op & Trace)].
- left;exact(conj Op(Yg4f s h t false r Mh Bad Trace)).
- right;exact(conj Op(Yg4f s h t true r Mh Bad Trace)).
Qed.
End Loss.
End Qc0n.

Module QbrA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbL QZi QT QU Qke Qax QbV QaP QaM Qbp QJ QN Qfs Qact.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=
if mark p then true else match p with
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) && preserves_to mark k q
|Seq a b=>framed k a && preserves_to mark k b
|_=>false end.
Lemma path_local mark target(t:S)p s k:
caller_path mark target t p s ->preserves_to mark k p=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];
cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First & Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybl k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Definition YjNy:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Ygr6 f:=negb(Ydv YjNy f).
Lemma Yh6m:
forallb(YaE gc_m2 Ygr6)(functions guestAst)=true /\
checked_spine gc_m2 Ygr6 after_sender=true /\gc_m2 gc_t2=true /\
preserves_to gc_m2(strlit "sender_address")after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ybpo(x z t:S)ls rt val addr:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
code post=Yi ->reached after_sender post gc_t2 t ->
Ya t(strlit "sender_address")addr.
Proof.
intros C(vs & Args & Look & _)Key post Cp To.
destruct Yh6m as(Closed & Spine & Mark & Prefix).
pose proof(YSE _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold Ya;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(m & -> & L & _).
unfold Ya in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End QbrA.

Module QFO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QZi QRK QT QU Qke QaE QBF QQ QeV Qbp QJ Qac Qbs QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition YX6:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail(hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else
match YcN with Dec _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YLu(hit:bool):=Seq YX6(nonce_tail hit).
Lemma YfFv(s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(YLu true,s)=(None,t))in E.
do 4(lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in
destruct(seq_split _ _ _ _ _ E)as[(a & _ & b)|(Bad & _)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.

Lemma Ygsk(s t:S)r:
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
(reached gc_t2 s(YLu true)s /\evaluate(YLu true,s)=(r,t)) \/
(reached gc_t2 s YcN s /\evaluate(YcN,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m & Guard & Tail)|(_ & Guard)].
- pose proof(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcN)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YfFv s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v & ->)|(v & ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v & ->)|(v & ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcN)s)(seq_left_run _ _ _))Step).
Qed.

Lemma nonce_route(s t:S)ev r:
mapped s ->YD s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s(YLu hit)u /\gas_step s u ev /\YXG s u /\
evaluate(YLu hit,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M A F E.
destruct(Ygsk _ _ _ F E)as[(Site & Done)|(Site & Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match YcN with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcN with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YLu false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YLu false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YLu false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Yam3 ev store)by(apply Ybr5;vm_compute;reflexivity).
assert(L:YXG s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step & Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj Tail eq_refl)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.

Lemma YawX(u last:S)hit addr o:
mapped u ->Ya u(strlit "sender_address")addr ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(YLu hit,u)=(o,last) ->
exists en fin rv after,reached(YLu hit)u(Yh guestFn_increment_nonce)en /\
Yl en=Yl u /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\locals after=locals u /\
reached(YLu hit)u(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold YLu in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after & Call & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YX6 in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yjh(YX6,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YcW u after None _ _ Call)as(pc & l & sh & rv & fin & (vs & Args & Lookup & Tick) & Body & Out & Loc).
assert(Enter:QJ.entry_call u(strlit "increment_nonce")sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End QFO.

Module Qc0o.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbrA Qcax Qa5x QPY QZi QFO QWp QKJ Qas QY QT QU Qap Qnl QaD QQ Qab QJ Qac Qaa QaR QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ygsb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\YcL bs addr /\
Live ev rec(ev+n2w 112)%w en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrk(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->YcL bs addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YeiQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
Ygsb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YPc p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qc0o.

Module Qc0p.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIQ Qbif Qbcf QWp Qvg Quw Qas QT QBZ QU QaK QZ QGB Qnl QaD QQ Qa6 QJ QN Qaq QdY QG QaT.
Import Qap Qb8 QkW QFC Qa2 ProtectedGlobal.
Open Scope N_scope.


Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).





Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14)
(Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_commit input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->YcL bs addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
Yaw t ev rec /\
YmC u t bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After(ws & item & L & _ & _ & _ & _ & _ & _ & Seed)
Fr Gap M Arg Key(((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _)Run.
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Range:Yol tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(Ya25 u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(YbEH u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YIs u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbD key _(Ybw key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(YeK u ev rec Stack)as(sp & _ & Low & Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+ intros i I;apply Message;unfold YA;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+ split;apply NewLinks;cbn[QaT.tx_rows List.In];tauto.
Qed.
End Loss.
End Qc0p.

Module QazK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.
Import QawJ.
Import Parameters.
Import QPl QaP.
Open Scope N_scope.


Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Yan6:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YDM _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(YBi a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YDM _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(YBi a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.


Local Opaque evaluate Yi.
Theorem Yasa {F}(s t:state 64 F)ret addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u /\Ya u(strlit "addr")addr /\fresh_output loaded u hp next /\table_heap_frame loaded u hp next /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros Map Addr Position Run.
rewrite Yan6 in Run.
destruct(YPO _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-Yan6;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(QbL.YdY _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl(Arg addr Addr)ReadRun)as(hp & Heap & Align & Cap).
destruct(YaB nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(Yagt before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
destruct(YaB nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaB nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply YoG in End;subst finish.
destruct(YcW updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yai updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->
Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybl _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybl(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybl _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).

exists(set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(Yaa hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj(Arg addr Addr)(conj ReadRun(conj AtCommit
(conj(CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(Yo updated(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans D Domain).
+ exact(eq_trans B Byte).
+ intros a _ Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
+ exact High.
- change(table_heap_frame loaded(set_locals ls'(dec_clock updated))hp(Yaa hp(n2w 56))).
constructor.
+ exact OldPtr.
+ change(Yo updated(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans D Domain).
+ exact(eq_trans B Byte).
+ intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(Yl saved=Yl last);exact Exit.
Qed.

Theorem Yb4t {F}(s t:state 64 F)ret addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u /\Ya u(strlit "addr")addr /\fresh_output loaded u hp next /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros M A R Run.
destruct(Yasa s t ret addr M A R Run)as(en & loaded & value & u & last & v & hp & next &
Path & E & Arg & Read & Visit & Key & Fresh & _ & Body & End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End QazK.

Module QduP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QDj QPl QbJ7 QaeS QazK QJ3 QWp QarQ Qvg Qas QT QU Qb8 Qan Qap Qnl QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN QkW QG Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem nonce_read input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->YcL bs addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Live ev rec a u /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns & R & Own)Run.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QduP.

Module QaUD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QaXW QFO QKJ Qqs Qb8 QZ Qap QaJ QaF QbV Qak Qaim Qp1 QQ QeV QgR Qqk QN Qajf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Example collision_shape:nonce_tail true=
Seq(Yt5 184 "create_gas")(Seq Yo2 YHU).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YdnP(s t:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yt5 184 "create_gas",s)=(None,t) ->Yvh ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yt5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq[184] (Yfl(strlit "ev")184)
(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj(conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(YcPO s t ev rec Fr Gap _ _ _ Q).
+ intros;rewrite Gl;reflexivity.
+ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+ intros i I;exact(R i ltac:(lia)).
- intros a([(i & I & ->)|Hi] & _);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply Ypy;[exact Fr|lia|lia].
Qed.

Theorem Ya24(s t:S)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->Yvh ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yt5 184 "create_gas",s)=(None,u) /\
evaluate(Yo2,u)=(None,v) /\evaluate(YHU,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(YaB(Yt5 184 "create_gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB Yo2 _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(YEM(Yt5 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM _ _ u t ex(proj1(YP _ _ _ _ A M))credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(YP _ _ _ _ A M)as Mu.
pose proof(YdnP s u ev rec Fr Gap St A)as X.
pose proof(Ycyq ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(YvY ev rec s u t X(YvY ev rec u v t Y _)).
refine(YaxV ev rec Fr Gap YHU v t 2 r reject_push_effect
(YP _ _ _ _ B Mu) (proj1(proj1 Y))C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End QaUD.

Module QduQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QZi QFO Qc0p Qc0o QduP QWp QKJ Qb9 Qvg Qas QY QT QU Qb8 Qan QaK QZ Qap Qnl QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG.
Import Qa9G QaXW QaUD.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition YdHQ(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
YcL bs addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykro input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ygsb s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,YdHQ post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A Key Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.

Lemma noncollision(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec ->
(forall i,i=168 \/i=176 ->Yj u ev i=Yj post ev i) ->
Yaw z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory u q) ->
YmC u z bs tx msg fence first ->YBf bs tx msg fence first z) ->
(forall z,Yaw z ev rec ->YBf bs tx msg fence first z ->Yvh ev rec z last ->False) ->
(exists hit,YdHQ post last ev rec ca o hit) ->YdHQ post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] & Case);[|exact Case].
destruct Case as(u & after & stop & addr & Lu & Rec & Handles & _ & _ & St & Hi & Heap & _ & _ & _ & Next & Run & End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(Ya24 after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(YvY ev rec after stop last R(YIL ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End QduQ.

Module QbKe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 Qaf6 QWp QarQ QSD QKJ Qbua QR9 QUK Qvg Qas Qxq QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj Qnl QaD Qhk QhE Qkl QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QY.
Import QbX8 QLy QUu.
Import QbJ9 QaPZ QZi QaeS Qb8 Qa7 Qke Q6R.
Import Qc0e Qc0n QaJh QaPg Q0F Qa4n Qa9G QciU Q8y Qa1 QaK Qca QaM.
Import Qa5y Qaxv Qqa Qad.
Import alignment.
Import Qcay QaVk Qc0g QaXW Qpx QbzF Qbr.
Import Qbrx QawO QbY Qau Q9n QbA.
Import QUL QbDf Qa5x QciO Qcax.
Import Qbrw.
Import Qc0o QduQ.
Import Qbry QbF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(YdM6 bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YBf bs tx msg fence first).

Definition YaTb(h t:S)second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YD pre ev /\YG ev /\w2n rec+104<=w2n ev /\Yaw pre ev rec /\
caller_path account_mark QaJh.sender_site x Yby en /\
reached Yby en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender post /\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last /\
(Live ev rec(ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\YaqI post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior /\Yo prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(Yaa ca(n2w 24)) /\w2n(Yaa ca(n2w 24))<=w2n Yy /\
Ya post(strlit "contract_address")ca /\YHA en x ev /\
Yo pre(Yaa ca(n2w 24)) /\Ywu post(Y8(memory post)ev 168)ca /\
YdHQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).

Definition Ydht op(h t:S)r:Prop:=
Launch h /\~Launch t /\
((op=240 /\YaTb h t false r) \/ (op=245 /\YaTb h t true r)).

Definition Yf3r:Prop:=forall y base,
Yfk base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->
Yxq s y(Yg4k bs pl rows n bo arr tx log buf address msg fence first lo s) ->
Yxq s y Ydht.

Theorem Yf3s input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf3r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
reached main sys(creation_body second)h ->
YdWe bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YaTb h t second r).
{ intros second Via Handler(pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & _ & _ & _ & _ & _ & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Read & Post & Tail & Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(YgEE s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,Yaw a ev rec ->Launch a ->Yvh ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaU r)by(destruct End as[(v & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
pose proof(YdpN _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v & _ & Fin)|(ex & w & q & _ & Frame & Err & Catch & Fin)].
- exact(Yc4V base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA)))
(YvY ev rec _ t y Back(YIL ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(YgAA base y bs pl rows n bo arr tx log buf address msg fence first lo Head
_ t w q ev rec ex(YP _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(YeBH _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YaUv _ _ _(proj1 Me)_ _ Caller).
- unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(YaT9 h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(Yc3H s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(YgK7 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow Alive)as[(v & Lv & Rec & Handles & Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(Ykro s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys(Yn _ _ _ _ _ _ Iter Site)
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ykrk s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A Key Mp Fr Gap Before After Flow _).
refine(YgK5 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(YgK4 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbKe.

Module QEr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFO QU QWA QAZ QQ QeV Qbp Qab QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition Yp7(r:option(result 64)):Prop:=
(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).

Lemma Yb7s(x y:S)k sh f args q r:
code x=Yi ->Yeu f=true ->Yp7 r ->
evaluate(DecCall k sh f args q,x)=(r,y) ->
exists b ls rt z val last,QJ.entry_call x f args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\
evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last.
Proof.
intros C Free[(v & ->)|(ex & ->)]Bind.
- exact(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;exact(Yjh(b,set_locals ls(dec_clock x))C(Yrw x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Definition YaAt:list(exp 64):=[
Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");
Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");
Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");
Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YTa:=Seq Yhr(panLang.Return(panLang.Const(n2w 1))).
Definition Y22:=DecCall(strlit "cm")One(strlit "child_message")YaAt YTa.
Definition YiiK:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Y22.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[]YiiK.
Proof. reflexivity. Qed.

Lemma YdFP(s t:S)k f g q r:
code s=Yi ->Yeu f=true ->
FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->
Yp7 r ->evaluate(DecCall k One f[]q,s)=(r,t) ->
exists v u last,reached(DecCall k One f[]q)s q u /\
FLOOKUP(globals s)g=Some v /\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros C Free Fn Flow Bind.
destruct(Yb7s s t _ _ _ _ _ _ C Free Flow Bind)as(b & ls & rt & z & v & last & Entry & Run & Shape & Ty & Tail & End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs & Args & Look & _);injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run];split;[exact E|auto].
Qed.

Theorem Ybdk(s t:S)sp fp ca sender r:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->
Yp7 r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s Y22 x /\Yl x=Yl s /\
Ya x(strlit "contract_address")ca /\Ya x(strlit "sender_address")sender /\
Ya x(strlit "child_mark")sp /\Ya x(strlit "child_mem_mark")fp /\
evaluate(Y22,x)=(r,z) /\Yl t=Yl z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(YdFP s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)
as(a & u & last & At & Read & -> & Body & End).
rewrite Sp in Read;injection Read as <-.
destruct(YdFP _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)
as(b & x & z & Next & Get & -> & Tail & Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as <-.
eexists;exists z;split;[exact(Yn _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End QEr.

Module Qa9I.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QEr Qks QT QU Qjn QJ Qac QN QCP Qajf Qav QcE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yau4:=match YfX with If _ p _=>p|_=>panLang.Skip end.
Definition YRI:=match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.

Lemma YfKC(s t:S)m r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yp7 r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->
let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in
exists z last,reached(Yh guestFn_start_child)s Yau4 u /\
Ya u(strlit "cm")m /\evaluate(Yau4,u)=(None,z) /\
reached(Yh guestFn_start_child)s YRI z /\
evaluate(YRI,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq YfX YRI,u)=(r,last) /\Yl t=Yl last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v & ->)|(v & ->)].
- destruct(Yara false _ _ _ _ _ _ v Run)as(x & last & [= <-] & B & ->);exists last;split;[exact B|reflexivity].
- destruct(Yara true _ _ _ _ _ _ v Run)as(x & last & [= <-] & B & ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last & B & End).
assert(Both:exists z,evaluate(YfX,u)=(None,z) /\evaluate(YRI,z)=(r,last)).
{ destruct Flow as[(v & ->)|(v & ->)].
- exact(Ydl YfX _ u last v(fun a b x Bad=>Yih YfX eq_refl a b _ Bad)B).
- exact(YEM YfX _ u last v C ltac:(vm_compute;reflexivity)B). }
destruct Both as(z & Prefix & Rest).
assert(Site:reached(Yh guestFn_start_child)s(Seq YfX YRI)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:Ya u(strlit "kind")(n2w 2)).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold YfX;cbn[Yh guestFn_start_child body].
lazymatch goal with |-child_run(If ?g ?a ?b)_ _ _ =>
exact(branch_run g a b u(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end.
- split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+ rewrite evaluate_eqn in Prefix;cbn[YfX Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+ exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End Qa9I.

Module QbeF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa9I Qks Qgg QT QU QaP Qoe QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Definition Y5d {F}(s z:state 64 F):Prop:=
(exists w,Ya z(strlit "csnap")w) /\
forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key Yfw ->
FLOOKUP(locals z)key=FLOOKUP(locals s)key.

Lemma YbpZ {F}(s z:state 64 F):
Ya s(strlit "kind")(n2w 2) ->
evaluate(Yau4,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->
Y5d s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(K0:Ya s0(strlit "kind")(n2w 2)).
{ unfold Ya,s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(YfX,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[YfX Yh guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(YaKV(strlit "csnap")YfX eq_refl s0 z None Prefix Logic.I)as Shape.
unfold YH3,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
match goal with |-context[FLOOKUP(locals z)?key]=>rewrite(Ybl key YfX eq_refl _ _ _ Prefix Logic.I)end;
unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbeF.

Module QaVn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeF QEr Qa9I Qks QY Qgg QU Quv Qak QeV QGE QBe QJ Qac QN QCP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma YiYx {F} g eid x(u t:state 64 F)r:
evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->Yl t=Yl u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
intros E;injection E as _ <-;reflexivity.
Qed.

Lemma YaAu {F}(en z last:state 64 F)m o:
code z=Yi ->Y5d en z ->Ya en(strlit "cm")m ->
Yp7 o ->evaluate(YRI,z)=(o,last) ->
(exists x,o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth,o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached YRI z YfJ z /\evaluate(YfJ,z)=(o,last)).
Proof.
intros C(_ & Keep)Cm Flow Run.
assert(Shape:YRI=Seq(If Ycag(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq Ya89 Ymh)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v & ->)|(x & ->)].
- right.
assert(M:Ya z(strlit "cm")m)by(unfold Ya;rewrite Keep by auto;exact Cm).
pose proof(YaQC(If Ycag(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)_ _ _ _ eq_refl Run)as Pass.
destruct(YK6 _ _ _ _ _ _ _ Run)as(G & Tail).
destruct(Yh0Z _ _ _ M G)as(depth & Cell & Low).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(QCP.YIP _ _ _ _ _ Run)as[(r & _ & G)|(u & G & Tail)].
+ exact(YiYx _ _ _ _ _ _ G).
+ exfalso.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(QCP.YIP _ _ _ _ _ Tail)as[(r & Eq & Open)|(w & Op & Af)].
* injection Eq as <-.
exact(Yjh(Ya89,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
* assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(YcHc w last x Cw Af).
Qed.
End QaVn.

Module QVd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qa2 QFC QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Definition YXl {F}(x y:state 64 F):Prop:=
forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.

Lemma Y93 {F}(x y:state 64 F)f v:
code x=Yi ->
(f=guestFn_destroy_storage \/ f=guestFn_mark_account_created \/ f=guestFn_modify_state_commit) ->
evaluate(Yh f,x)=(Some(panSem.Return v),y) ->
YXl x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k(preserves_key k 14)(Yh f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(YbD key _(Ybw key 14)_(A key In)x y _ C Run).
Qed.
End QVd.

Module Qbuc.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QaA QY Qjc QT QU QZ QaI QQ Qgr QeR QS6 Qmy Qbf QaG QbOr QaxT QN Qaq QdY Qar QaO Qad Qeu Qng QaT QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YdSk {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YHW hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfH s tx peer) ->YfH t tx peer) /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yc7E s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & _ & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YpT t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(Yed s t hp other Row Domain Byte).
assert(Apart:Yat(YV other)r).
{ exact(Ya84 s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(YjU s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(YeZ _ _))Apart b len Seg)Cell).
Qed.

Theorem Ye0H {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yv selected) ->
YaM s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YHW hp selected key ->
YbS s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj s base off(Yv row) ->YaM s hp row ->
Yat owns row ->Yat(YV row)selected) ->
mapped s ->Ya s(strlit "t")(Yv selected) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yc7E s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & _ & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(YjU s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(YeZ _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem Ye0z {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->
Yj s tx(record_offset spec)=Word(Yv row) ->
YaM s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YHW hp row key ->mapped s ->Ya s(strlit "t")(Yv row) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R(Tables & Indexes & Floor & Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj s base off(Yv q) ->YaM s hp q ->
Yat(YR bs pl rows n bo arr tx log builder fence first)q ->
Yat(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Ybyn s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(Ye0H s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)
as(Ready & Reads).
destruct(YdSk s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)
as(_ & Fields & Linked & Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(Yhg s t tx Floor);intros peer In;exact(Fields _(transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qbuc.

Module Qbdx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QhC QVT Qb9 Qbuc QTB QY QT QDp QCT QU QaD QaI QQ Qgr QPV Qab Qbn QJ QeR QfY Qac Qag QbW Qh5 Qie QXG QaG QQ3 QbOr Qaq Qar QaO Qad Qeu Qng QaT Qcd.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Ycj1 {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
Ya en(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
Yb1 s t bs tx msg fence first /\
forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(Yx3 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb1 s z bs tx msg fence first).
{ intros X RX;refine(proj1(Yb8M s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(Yajc z bs tx msg fence first ca account_row stop row
(Yb2 s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaM z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 16=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj z base off(Yv q) ->YaM z stop q ->
Yat(YR bs pl rows n bo arr tx log builder fence first)q ->
Yat(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Ybyn z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Ye0H z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(YdSk z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(Ycd last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdD last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(Yhg s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YAf last t tx spec(f_equal(@Yx F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yabr z(Yv row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yati z last bs tx msg fence first account_row(Yv row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & _).
exact(Ya1 last t _ _ _ _ _ End X
(Yd4 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:YA fence(w2n first-w2n fence)a)by(unfold YA in *;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YA in Cell;apply Write;[left;lia|lia].
Qed.
End Qbdx.

Module Qbch.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 QhC Qbdx Qb9 QNR QT Qbpt QU QaD QQ Qa6 Qab QJz QeR Qac Qag Qei QaDR QaYM QaG QN Qaq Qaz Qby QaO Qeu Qng QaT QAy.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem Ya3n {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->Yb4 en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
Yb1 en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
Yb1 en st bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YA msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Pass & Scratch & Message);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Scratch & Message).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Ycj1 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yb2 en u _ _ _ _ _ _ Pass CK)Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(Ybkc en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(YYz en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End Qbch.

Module Qc0q.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.

Import QdV QaA Qbuc Qbb QY Qjc QT QU QlY QZ Qg6 QcsO QaI QQ Qgr QfY Qac Qag QbW QS6 Qmy Qbf QaG Qaq QdY Qar QaO Qad Qeu Qbm Qng QTw QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YkKX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yaj s tx 8(Yv row) ->YaM s hp row ->
Yas row=20 ->YHW hp row addr) ->
evaluate(YdR 8 "addr",s)=(None,t) ->R t /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(YkP s t 8 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yv row)).
{ change(Yj(Yl en)tx 8=Word(Yv row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(YdSk en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(YhL s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:Yak t bs pl rows n bo arr tx log builder msg fence first)
by(exact(Ycd fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->YfH t tx spec).
{ intros spec Member;exact(YAf fin t tx spec(f_equal(@Yx F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(YdD6 t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(Y4G s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(Yhg en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yv item) ->Ybb s hp item ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv peer) ->
Ybb s hp peer ->Yat(YV peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(Ybg s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yv selected))in Cell.
assert(First:selected=item).
{ apply(Ya6 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya6 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yv old)(map Yv fresh)Unique(Yv item)
(in_map Yv old item Selected)ltac:(rewrite Equal;exact(in_map Yv fresh peer Kept))).
Qed.

Theorem YgTX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->
Yas row=20 ->YHW hp row addr) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(Yoj s t bs(Yv row)ret(proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:Yj en bs 72=Word(Yv row)).
{ change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaM en hp row)by(exact(YhL s en hp row Entry Linked)).
assert(MemberBlock:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(Yc7E en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaC row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & _ & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->YfH fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YpT fin hp stop peer(proj1 Span)).
apply(Yed en fin hp peer Row Domain Byte).
assert(Apart:Yat(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(Ycu en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(YjU en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(YeZ _ _))Apart b len Seg)Cell). }
assert(BlockF:YcB fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yeb fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(YdD6 fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(Yhg en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qc0q.

Module QblH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA QaOH Qc0q QT QU Qan Qaj QMX QaI QQ QbZ Qab Qai QJ Qag QbW QS6 Qnu Qaa QKO Qaq QdY Qar QG Qad Qcd.
Open Scope N_scope.

Local Abbreviation optional := (Yh guestFn_get_account_optional).


Lemma Ye0x {F}(s:state 64 F)base off bytes key hp row:
YeR s base off bytes key ->Yo s hp ->Yaj s base off(Yv row) ->
YaM s hp row ->Yas row=bytes ->YHW hp row key.
Proof.
intros(h & other & H & A & T & _ & Q)P B R _.
unfold Yo in H,P;rewrite P in H;injection H as <-.
assert(Same:row=other)by(apply(Ya6 s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.

Theorem YdSf input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
R s ->w2n YF<=w2n bs ->Ya s(strlit "addr")addr ->
YeR s tx 8 20 addr ->YeR s bs 72 20 addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x /\forall a,YA msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y ->
(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory y a=memory x a) ->P y).
{ intros x y(Ready & Old)New Keep;split;[exact New|].
intros a Cell;rewrite <-Old by exact Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YA in *;lia]. }
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first optional s Ms P
_ _ _ _ s t addr ret(reached_root _ _)(proj1 Live)TxKey BlockKey Key Run(conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq(L & Start);split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+ intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(YkKX x y bs pl rows n bo arr tx log builder msg fence first key
M(proj1 I)A(fun hp row=>Ye0x x tx 8 20 key hp row Q)Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(YgTX x y bs pl rows n bo arr tx log builder msg fence first key val
M(proj1 I)A(fun hp row=>Ye0x x bs 72 20 key hp row Q)Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read(Ready & Old).
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
destruct(Ye2a input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New & Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End QblH.

Module Q2R.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qi7 QhC QblH QAs Qb9 QVU QT QU Qan Qvz QbZ Qai QJ Qag Qaa QN Qaq QdY QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YXk input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\Yb1 s t bs tx msg fence first /\
forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\Yb1 s u bs tx msg fence first /\
forall a,YA msg 176 a ->memory u a=memory s a).
refine(YKR input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl)))_ _ _ _ Call).
- intros u w Frame(L & Own & Msg).
split;[exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(Ya1 u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live & Indexes & Ord & Links) & Own & Msg)F.
split;[exact(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(Yxg u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold YA in In;lia.
- intros en last rv At Fr Ad(L & Own & Msg)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YkJ en bs tx msg fence first ca(Yb2 s en _ _ _ _ _ _ Own Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(YdSf input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ intros X H;exact(YaKe input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)X(Own X H)).
+ intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Q2R.

Module Qc0r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qi7 QbL QbOL QT QU QbZ Qc2 Qai Qaf QL2 QJ QfY Qgh Qnu Qaa QaG QN QoD QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yifl input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YeR s tx 8 20 key ->Ya s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yahb input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite Yvf in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yvf;exact(reached_root _ _)).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(Ynf s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Ya8v input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qc0r.

Module QciX.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QhC Q2R QAs Qb9 QT QU Qan Qvz QQ QbZ QaNp Qai QJ Qac Qag Qaa QN Qaq QdY QG Qad.
Import Qc0r QPl QazK QTN Qab QFC Qbo Qqa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Ydpv input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u /\Ya u(strlit "addr")ca /\
Tables u /\Yb4 u bs tx msg fence first ca /\Yb1 s u bs tx msg fence first /\
(forall a,YA msg 176 a ->memory u a=memory s a) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Yb1 s z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory s a) /\
forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb2 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+ intros key In;rewrite <-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(Ysn g z _(proj1 Mg)Get);auto].
rewrite G;exact(YJO g z sp val Mg G Get).
+ intros a H Fit;rewrite <-(f_equal memory E:memory g=memory s).
exact(Yifl input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(proj1 L)ca(proj1(YkJ g bs tx msg fence first ca K(proj1(proj2 L))))
Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Msg & Scratch).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb1 s u bs tx msg fence first)by
(intros X H;exact(proj1(Yxg z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj(Yb2 s u _ _ _ _ _ _ Pass Key)
(conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
pose proof(Yc7 z hp h(fresh_old _ _ _ _ Fresh)Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold YA in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names & High);split.
+ intros key In;rewrite <-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End QciX.

Module QzY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa06 QhC Qvg QNR QeH Qas QT Qah QaK QaU Qnz QGB QaD Qbk QQ Qa6 Qaf QJ Qac QaYM Qaa QN Qaq QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.

Lemma dispatch_journal input ctxt s0 k d p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d p u ->Y3l key ->
FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later(Stable & Checks).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yam _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(Yam _ _ Checks _ _ _ _ Cs Stable From)).
Qed.

Theorem YbpY input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_destroy_storage)en ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
Yb4 t bs tx msg fence first ca /\YKi en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq(ws & item & L & _ & _ & _ & _ & _ & _ & Seed)
M(R & Ix & Order & Links)Key SK Before After Run.
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YaqE en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y13 en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yb2 en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QzY.

Module QblI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEr Qgg QT QU Qbp QxT QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.



Import Q0F QCD Qke.

Definition YaqG(t:S)r(stop:S) (o:option(result 64)):Prop:=
forall(fin:S) (child:option(result 64)),Yl stop=Yl fin ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->
Yl t=Yl fin /\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).

Lemma Yhat(s t:S)r:
Ya s(strlit "started")(n2w 1) ->evaluate(QCD.after_started,s)=(r,t) ->
Yl t=Yl s /\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QCD.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|eexists;reflexivity].
Qed.

Lemma Ya3p(t u en mid stop:S)r o:
YZf u en mid t r ->evaluate(Yby,en)=(o,mid) ->
Yl mid=Yl stop ->YaqG t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex & R & G & F)|(v & w & G & Tail & F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad & _)|(x & X & C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A & x & X)|(ex & Bad & _)];[|discriminate].
injection A as ->.
destruct(Yhat(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))_ _ ltac:(unfold Ya,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity)Tail)
as(H & y & Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End QblI.

Module QduR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QIQ Q5W QWp Qb9 Q8N QcHz QaIQ QY QZ Qap QN.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YkZZ(s pre u a:S)ev rec tail:
YG ev ->w2n rec+104<=w2n ev ->Yn5 pre ev rec ->
YzL s pre ev rec ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->
Ycaf bs tx msg fence first ev rec tail s ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->Yj u ev i=Yj pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->
YmC u a bs tx msg fence first ->
Ycaf bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save
((_ & (_ & ap & bp & Lp) & _ & _ & _) & _)
(((Reg & _ & _ & Field) & (_ & au & bu & Lu) & _ & Msg & High) & _)
Band Slots After(Keep & Words & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yj a ev i=Yj u ev i).
{ intros i I;apply After;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YkZ0 bs tx msg fence first ev rec tail s a Save _
(YeA _ _ _ _ _ _ _ _(Y0f _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_ & Records & Logs & Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+ intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+ split.
* intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B & T).
apply Inside;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
* intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YTN pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End QduR.

Module Qct0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QFO QWp Qas QU Qb8 Qap Qnl QJ Qnu Qaa QN QdY.
Import QblI.
Import Qa9G Q5W QY Qia QZ Qcc QaE QbS Qjp.
Import QIQ Qb9.
Import QcHz QduR.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition YdpH(a:S)ev rec:Prop:=
(forall y,Yaw y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->
YmC a y bs tx msg fence first ->YBf bs tx msg fence first y) /\
YBf bs tx msg fence first a /\Yn5 a ev rec /\
Yj a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
Ycaf bs tx msg fence first ev rec tail a.

 
Theorem YhxD h t second r:
YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,YaqG t r stop o /\
reached(creation_body second)h(nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ya after(strlit "sender_address")sender /\YcL bs sender /\
Ya after(strlit "contract_address")ca /\Yb4 after bs tx msg fence first ca /\
~YcL bs ca /\
(YeR after tx 8 20 ca /\YeR after bs 72 20 ca) /\
YdpH after ev rec.
Proof.
intros(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
entry & after & stop & sender & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ya3p _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(Ydpg after bs tx msg fence first ca Owner)|].
split;[exact(YkJ after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p & c & _ & _ & _ & Old & _ & _ & _ & _ & _ & Between &
(tail & root & stack & (_ & _ & Chain) & Nest & hp & _ & _ & _ & _ & _ & Up & Handles & Save) & LivePre & _ & _ & Commit & _).
pose proof(proj1 Pre)as(E & C & _);pose proof(proj1 Old)as(E' & C' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite C in C';injection C' as <-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yj entry rec i=Yj pre rec i).
{ intros i I;apply Band;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yj entry ev i=Yj pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky & My & Links).
destruct Heap as(Ka & Ma & _).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(YeA _ _ _ _ _ _ _ _ Ka Ky)
(conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+ split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(YkZZ bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 pre after ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ Nest))_).
intros q([(i & Small & ->)|Above] & _).
* rewrite High;[apply Keep;lia|rewrite Yq by(pose proof(w2n_lt ev);lia);lia].
* rewrite High by lia.
destruct LivePre as((_ & _ & _ & _ & Hpre) & _).
destruct LiveU as((_ & _ & _ & _ & Hu) & _).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qct0.

Module QWL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Q8a QEr QtN QkI Qqi QY QT QU QQ Qat Qbp QJ Qac QN QnL.
Open Scope N_scope.


Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Lemma Ydpy(x:S)vs ls rt sender ca:
extra.OPT_MMAP(eval x)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya x(strlit "sender_address")sender ->Ya x(strlit "contract_address")ca ->
Ya(set_locals ls(dec_clock x))(strlit "caller")sender /\
Ya(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn[YaAt extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
split;reflexivity.
Qed.

Theorem Ybdl(x z:S)ev sp fp ca sender r:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->
Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->
Yp7 r ->evaluate(Y22,x)=(r,z) ->
exists m site last,reached Y22 x YTa site /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj x ev 168 /\Yj site m 160=Yj x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
evaluate(YTa,site)=(r,last) /\Yl z=Yl last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(Yb7s x z _ _(strlit "child_message")YaAt YTa r(proj1 M)
ltac:(vm_compute;reflexivity)Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock x)vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(Ydpy x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YaTX en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
destruct(YcL3 en t fp sp gas bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(YOX en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(YUk en t fp sp gas bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold YwE;lia.
Qed.
End QWL.

Module QduS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QFO QWp Qas QU Qb8 Qap Qnl QJ Qnu Qaa QN QdY.
Import Qbl Qct0 QEr QWL Qb9 QmP Qov Qbg QQ Qac QY QZ QT Qab.
Import QblI.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem YhJh h t second r:
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,YaqG t r last o /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after YTa site /\
Yp7 o /\evaluate(YTa,site)=(o,last) /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj after ev 168 /\Yj site m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
YcL bs sender /\Yb4 site bs tx msg fence first ca /\
~YcL bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YdpH bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YhxD s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & NotLow & _ & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(Ybdk a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yb2 a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End QduS.

Module QaHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEr Qgg QT QU Qbp QxT QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Definition create_args:list(exp 64):=[
Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");
Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);
panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:YTa=
Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.

Theorem YbE2(s t:S)m sp fp ca r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->Ya s(strlit "contract_address")ca ->
Yp7 r ->evaluate(YTa,s)=(r,t) ->
exists en fin o,reached YTa s(Yh guestFn_start_child)en /\
Yl en=Yl s /\Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "child_mark")sp /\Ya en(strlit "child_mem_mark")fp /\
Ya en(strlit "out_start")(n2w 0) /\Ya en(strlit "out_size")(n2w 0) /\
Ya en(strlit "contract_address")ca /\YiE en Yfw /\
evaluate(Yh guestFn_start_child,en)=(o,fin) /\Yl t=Yl fin /\
((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v & H)|(ex & H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:QJ.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(YaEr s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C,Ybli in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8(split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value & ->)|(ex & ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+ injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End QaHA.

Module Qc0s.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QFO QWp Qas QU Qb8 Qap Qnl QJ Qnu Qaa QN QdY.
Import Qbl Qct0 QEr QWL Qb9 QmP Qov Qbg QQ Qac QY QZ QT Qab.
Import QduS QaHA QxT Qgg QBe.
Import QblI.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).





Theorem Yjnt h t second r:
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
Yl t=Yl fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after(Yh guestFn_start_child)en /\
Yp7 o /\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca /\Ya en(strlit "child_mark")sp /\
Ya en(strlit "child_mem_mark")fp /\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiE en Yfw /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender /\Yj en m 32=panSem.Word ca /\
Yj en m 152=Yj after ev 168 /\Yj en m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
YcL bs sender /\Yb4 en bs tx msg fence first ca /\
~YcL bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YdpH bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Bad & Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YbE2 site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yb2 site en bs tx msg fence first ca(Ya1 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qc0s.

Module QSX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qbb QaZQ Qbg QPV QJ Qbf QN QdY QdO QaO Qad Qeu Qbl QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import Parameters.
Import ListNotations.

Lemma YafB {F}(x t:state 64 F)root site bs pl rows n bo arr tx log builder msg fence first(m fp sp:word 64):
reached root x site t ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals x |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path(R & Ix & Order & Links)Gl Low Outside.
pose proof(YbN _ _ _ _ Path)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp & _ & _ & _ & H & Al & Hi & BT & _).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(YTM x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al(conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YcJE x t bs pl rows n bo arr tx log builder msg fence first hp hp false(Build_record_table 8 20 24 32)a R H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(As & Ar).
destruct(YcJE x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia)Sb Rb(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(Bs & Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+ assert(Own:YR bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YSg x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a Lo))as(Cells & Transfer).
split.
* apply(Yhg x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
* intros spec Member;exact(Transfer spec Member(Links spec Member)).
Qed.
End QSX.

Module Qct1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln.
Import QoF Qcv QbP.
Import QRb Q1S QwM.

Import QadG Qqc Qqo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YjGW {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YcQr e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yge ds parent)
by(apply(Ya7i e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YesH ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(Ye1C ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Mem;reflexivity]].
Qed.

Theorem YihX {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16 /\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Ydvq e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YD x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yge x parent)
by(apply(Ya7i mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yqx x parent prev)by exact(YaKq mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Ya3o sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YbYT x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Yc0 _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YP _ _ _ _ Ea Mx)as Ma.
destruct(YdpR a y parent ew(proj1 Ma)(YHb _ _ _ Ka Evx)Fr(YaO0 _ _ _ Ka Empx)Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(YcG2 y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:Yaky x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YbSR _ _ _ _(YbBl _ _ _ Pa)Wy a0 H0). }
assert(K:YV7 x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YanD _ _ _ Ka Ky k I). }
split;[exact(YHb _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Memx;exact Hcap]].
Qed.

Theorem Yklr {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16 /\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YjGW e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(YihX e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qct1.

Module QPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QlI Qc6 Qcy QiV QDF.
Import QadG Qqc Qqo.
Import Qya Qct1 Q2P.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Yb9F(fin:state 64 HostMemory.HostMemory)child rec parent prev:
YDX fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16 /\Yj mid parent 232=Yj fin parent 232) ->
YaVq fin.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38)Cr.
exact(YiLy fin parent sp cap H1 H7 H19 H20 H21 H22
(fun q u args L C=>Yklr fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End QPy.

Module QcHG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln.
Import QoF Qcv QbP.
Import QRb Q1S QwM.

Import QadG Qqc Qqo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YjGX {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232 /\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YcQr e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yge ds parent)
by(apply(Ya7i e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YesH ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold Y9Y;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(Ye1C ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(YHb _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold Y9Y;left;reflexivity)),Mem;reflexivity]].
Qed.

Theorem YihY {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16 /\Yj mid parent 232=Yj e parent 232 /\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232 /\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Ydvq e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap & Hbase).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YD x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yge x parent)
by(apply(Ya7i mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yqx x parent prev)by exact(YaKq mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Ya3o sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YbYT x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W & K).
split;[exact(YHb _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold Y9Y;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Yc0 _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YP _ _ _ _ Ea Mx)as Ma.
destruct(YdpR a y parent ew(proj1 Ma)(YHb _ _ _ Ka Evx)Fr(YaO0 _ _ _ Ka Empx)Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(YcG2 y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:Yaky x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YbSR _ _ _ _(YbBl _ _ _ Pa)Wy a0 H0). }
assert(K:YV7 x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YanD _ _ _ Ka Ky k I). }
split;[exact(YHb _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold Y9Y;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold Y9Y;left;reflexivity)),Memx;exact Hbase]].
Qed.

Theorem Ykls {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YG parent ->Yge e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e YdO ds ->memory ds=memory e ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Yco sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16 /\Yj mid parent 232=Yj e parent 232 /\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->
YD u parent /\Yj u parent 16=Yj e parent 16 /\Yj u parent 232=Yj e parent 232 /\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YjGX e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(YihY e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QcHG.

Module EndsPush.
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
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QMn Qis.
Import QRa QpG Qeq.

Import QaaT QQv QPa QvJ.
Import Qjt Qgb QG7.



Import QS7 QDK QBk QdX Qd6 QbF Qet.
Import QoF Qcv QbP.
Import QRb.
Import QdS.
Import QbV Qbp QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qaa Qab QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Qld Q1S Qcz QDF.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap QiV Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import Qah Qa3 QaY Q2P QaC.
Open Scope N_scope.

 
Fixpoint ends_push(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push")
|Seq _ b=>ends_push b
|If _ a b=>ends_push a && ends_push b
|Dec _ _ _ a=>ends_push a
|DecCall _ _ _ _ a=>ends_push a
|_=>false end.

Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.

Theorem YfTJ(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->
forall w,evaluate x=(None,w) ->Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->Yj w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(YLd _ _ _ _(YwQ _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with
|evaluate(Dec ?x ?sh ?e ?a,_)=_ =>
pose proof E as E0;destruct(YdH _ _ _ _ _ _ E)as(val & u & V & Ea & ->);
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;
destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];
exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea)
|evaluate(Seq ?a ?b,_)=_ =>
destruct(Ya3 _ _ _ _ E)as(m & Ea & Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb)
|evaluate(If ?g ?a ?b,_)=_ =>
apply Bool.andb_true_iff in Q as[Qa Qb];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;
destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;
pose proof(l_branch g a b s wd G)as C;
destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)]
|evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;
destruct(_ && _)%bool eqn:Sh;[|discriminate E];
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;
destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;
exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body)
|evaluate(panLang.Call ?o ?f ?args,_)=_ =>
destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];
apply bool_decide_spec in Q;subst f;exact(Site s args w R E)
end.
Qed.
End EndsPush.
End EndsPush.

Module QcHH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qln QbU Ql5 Qia QbF QMn Qis Qa3.
Import QRa Qdc QpG Qnx Qeq.
Import Qao.
Import QaaT QQv QPa QvJ QBT.
Import Qacr QBc Qjt Qgb Qd6 QdS QG7.
Import QabP.
Open Scope N_scope.

 
Theorem YkkU {F} (s t:state 64 F)ev base capacity sp ret:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\Yj t ev 8=panSem.Word base /\Yj t ev 232=panSem.Word capacity /\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u capacity _(YeC x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp /\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S & C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YcwO y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body)as(Gl & Slot & C' & H).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold Yj in *;rewrite Mem;auto].
Qed.

 
Lemma Ykk7 {F}(x z:state 64 F)args body ls rt rv ev base sp cap:
mapped x ->YG ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
Yj x ev 8=panSem.Word base ->Yj x ev 16=panSem.Word sp ->Yj x ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->
QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
globals z=globals x /\Yj z ev 8=panSem.Word base /\Yj z ev 232=panSem.Word cap /\Yj z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(YB4 x args body ls rt(proj1 M)Enter)as(-> & Width).
exact(YkkU(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End QcHH.

Module QcHI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import Qaa QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags QwA.
Import QagY QOw QYE Qbl QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QlI Qc6 Qcy QiV QDF.
Import QadG Qqc Qqo.
Import Qct1.
Import QJ QbU Qaf Qbw ProtectedGlobal.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import QabP.
Import Qah Qa3 QaY Q2P QaC.
Import QPy QcHG EndsPush QcHH Qya.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YeoR {F}(s z:state 64 F)f args:
evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->
exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0 /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];
try solve[discriminate E];
try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as <-;exists vs,b,ls,rt,v,u;auto.
Qed.

 
Theorem YiIA(fin:state 64 HostMemory.HostMemory)child rec parent prev:
YDX fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16 /\Yj mid parent 232=Yj fin parent 232 /\Yj mid parent 8=Yj fin parent 8) ->
exists sp cap,Yj fin parent 16=panSem.Word sp /\Yj fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
forall u args z,lreach(Yh guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38)Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(Ykls fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))
as(Act & K16 & K232 & K8).
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ L))as Mu.
destruct(YeoR u z _ args E)as(vs & b & ls & rt & v & u' & A & Lk & Ck & Run & ->).
destruct(Ykk7 u u' args b ls rt v parent base sp cap Mu H7 Act
ltac:(rewrite K8;exact H18)ltac:(rewrite K16;exact H19)ltac:(rewrite K232;exact H20)H21 H22 H23
(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_ & _ & _ & Hh).
exact Hh.
Qed.
End QcHI.

Module QcaH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa9I QY QyN QU QaC QaY QcHI QJ Qac Qpi QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ycka:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition YblR f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition YbE7:=Seq(YblR(strlit "destroy_storage"))
(Seq(YblR(strlit "mark_account_created"))(YblR(strlit "increment_nonce"))).

Lemma YdpU(s u:S)m:
code s=Yi ->Ya s(strlit "cm")m ->
evaluate(Ycka,s)=(None,u) ->Yl u=Yl s /\Ya u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }

rewrite evaluate_eqn in Call;cbn[Ycka evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as <-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.

Lemma YfLj(s z:S)m ca:
code s=Yi ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->
evaluate(Yau4,s)=(None,z) ->
exists x last,reached Yau4 s YbE7 x /\Yl x=Yl s /\
Ya x(strlit "target")ca /\evaluate(YbE7,x)=(None,last) /\Yl z=Yl last.
Proof.
intros C Cm Cell Run.
change(Yau4)with(Seq Ycka(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YbE7))in *.
destruct(Ya3 _ _ _ _ Run)as(u & Snap & Rest).
destruct(YdpU _ _ _ C Cm Snap)as(Eq & M).
destruct(YdH _ _ _ _ _ _ Rest)as(v & last & Arg & Body & ->).
destruct(YWb _ _ _ _(Ybc _ _ _(n2w 32)M)Arg)as(w & -> & Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold Yj in Cell;rewrite Cell in Mem;injection Mem as <-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.

Lemma YblS(s t:S)f key body ca:
code s=Yi ->FLOOKUP Yi f=Some([(key,One)],(body,One)) ->
Ya s(strlit "target")ca ->evaluate(YblR f,s)=(None,t) ->
exists en last ret,reached(YblR f)s body en /\Yl en=Yl s /\
Ya en key ca /\evaluate(body,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\Ya t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(YeoR _ _ _ _ Call)as(vs & b & ls & rt & v & u & Args & Lookup & Clock & Run & ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as <-.
assert(Entry:QJ.entry_call s f[Var Local(strlit "target")]b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] => assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as <- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY |+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End QcaH.

Module Qa8s.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QEr Qa9I QcaH QY QT QU QaY Qaf QJ Qac Qaa QN.
Import QbeF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YbW2(s:S)ca body(u v:S):Prop:=
reached(Yh guestFn_start_child)s body u /\Ya u(strlit "addr")ca /\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition creation_trace(s:S)ca z:Prop:=
exists a b c d e f,
Yl a=Yl s /\YbW2 s ca(Yh guestFn_destroy_storage)a b /\
Yl c=Yl b /\YbW2 s ca(Yh guestFn_mark_account_created)c d /\
Yl e=Yl d /\YbW2 s ca(Yh guestFn_increment_nonce)e f /\
Yl z=Yl f.

Theorem YaNj(s t:S)m ca r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 32=panSem.Word ca ->Yp7 r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->
exists z last,Y5d s z /\creation_trace s ca z /\reached(Yh guestFn_start_child)s YRI z /\
evaluate(YRI,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(YfKC s t m r C Cm Kind Flow Run)as(z & last & Site & M & Init & Guard & Rest & End).
exists z,last;split;[exact(YbpZ _ _ Kind Init)|split;[|auto]].
destruct(YfLj(set_var(strlit "csnap")(ValWord(n2w 0))s)z m ca C M Cell Init)as(x & fin & At & Eq & Target & Writes & Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya3 _ _ _ _ Writes)as(y & Delete & More).
destruct(Ya3 _ _ _ _ More)as(w & Mark & Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YblS x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca
(YN _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(YblS y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca
(YN _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c & d & v' & Q & D & Adr & Mk & E & Tw).
destruct(YblS w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca
(YN _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e & f & v'' & R & F & Arg & Inc & G & _).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qa8s.

Module Qct2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QzY Qc0s QEr Qa9I QSX Qa8s Qb9 Qvg QNR Qas QT QaK QaD QQ Qa6 Qab QJ Qac Qag Qaa QN Qaq QdY QG.
Import Qb8 Qap Qnl QFO Qgg QY QU.
Import QVd QFC.
Import QbeF.
Import Qct0 Qa9G.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Lemma YcMX(x y:S)ca:
Yl y=Yl x ->Tables x ->Key x ca ->Tables y /\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yb2 x y bs tx msg fence first ca(Ya1 x y _ _ _ _ _ Eq)K).
Qed.

Definition YcM0(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=
exists after ev rec sender sp fp m fin,Yl fin=Yl last /\
Yl t=Yl fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after(Yh guestFn_start_child)en /\
Yp7 o /\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca /\Ya en(strlit "child_mark")sp /\
Ya en(strlit "child_mem_mark")fp /\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiE en Yfw /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender /\Yj en m 32=panSem.Word ca /\
Yj en m 152=Yj after ev 168 /\Yj en m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
YcL bs sender /\Yb4 en bs tx msg fence first ca /\
~YcL bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YdpH bs tx msg fence first after ev rec.

Theorem Yihe input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca c endmark e f z last o,
YcM0 h second en ca o last t r /\Y5d en z /\YXl en c /\reached(creation_body second)h(Yh guestFn_start_child)en /\
reached Yz d(Yh guestFn_mark_account_created)c /\
mapped c /\Tables c /\Key c ca /\YKi en c bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,YA msg 176 a ->memory c a=memory en a) /\
YbW2 en ca(Yh guestFn_mark_account_created)c endmark /\
Yl e=Yl endmark /\YbW2 en ca(Yh guestFn_increment_nonce)e f /\
Yl z=Yl f /\reached(Yh guestFn_start_child)en YRI z /\
Yp7 o /\evaluate(YRI,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Yjnt s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(x & ev & rec & ca & sender & sp & fp & m & en & fin & o & Facts).
pose proof Facts as(_ & _ & At & Next & Flow & Run & Cm & Kind &
_ & _ & _ & _ & _ & _ & Low & _ & _ & _ & Gl & _ & Cell & _ & _ & Outside & _ & _ & _ & T & _ & K & _).
pose proof(YafB x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YaNj en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)
as(z & last & Loc & (a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & Mark & E & Inc & F) & Guard & Rest & Exit).
destruct(YcMX en a ca A Te K)as(Ta & Ka).
destruct(YbpY input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site(Yn _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(YcMX b c ca B Tb Kb)as(Tc & Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(Y93 a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YCu en a c _ _ _ _ _ _(YCu a b c _ _ _ _ _ Step _)).
+ exact(YuU en a _ _ _ _ _(f_equal Yx A)(f_equal memaddrs A)(f_equal be A)).
+ exact(YuU b c _ _ _ _ _(f_equal Yx B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qct2.

Module QaJT.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QdV QaA QaB QhC Qb9 Qbuc QTB QY QT QU QQ Qac Qag Qh5 QxQ Qaq QdY Qar QaO Qad Qbm QaT Qcd Qav Qae.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YQZ {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Yb4 s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
R t /\Yb1 s t bs tx msg fence first /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:Yv stored=Yv row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yv stored))in Stored;
change(Yj s tx 56=Word(Yv row))in Cell;congruence).
rewrite Val in Slot.
destruct(YkP s mid 56 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yv row))
by(change(Yj(Yl en)tx 56=Word(Yv row));rewrite Entry;exact Cell).
pose proof(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yhs s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(Yajc en bs tx msg fence first addr created_row hp row
(Yb2 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Ye0z en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last & Frame).
split.
- exact(Yeb fin(empty_locals mid)bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+ intros X RX.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yabr en(Yv row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yati en fin bs tx msg fence first created_row(Yv row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post & _).
exact(Ya1 fin(empty_locals mid)bs tx msg fence first Exit X
(Yd4 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+ split.
{ intros a High;change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry;exact(YJ9 en fin hp row addr(n2w 1)value(proj1 RowE)Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:YA fence(w2n first-w2n fence)a)by(unfold YA in *;lia).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(Frame fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End QaJT.

Module QduT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QzY Qc0s QEr Qa9I QSX Qa8s Qb9 Qvg QNR Qas QT QaK QaD QQ Qa6 Qab QJ Qac Qag Qaa QN Qaq QdY QG.
Import QaJT Qct2 QU.
Import QVd QFC.
Import QbeF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Theorem Yihj input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca e f z last o,
YcM0 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\Y5d en z /\YXl en e /\
reached(creation_body second)h(Yh guestFn_start_child)en /\
reached Yz d(Yh guestFn_increment_nonce)e /\
mapped e /\Tables e /\Key e ca /\Yb1 en e bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,YA msg 176 a ->memory e a=memory en a) /\
Ya e(strlit "addr")ca /\(exists ret,evaluate(Yh guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
Yl z=Yl f /\reached(Yh guestFn_start_child)en YRI z /\
Yp7 o /\evaluate(YRI,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Yihe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)
as(en & ca & c & v & e & f & z & last & o & Init & Loc & Keys & Reach & _ & Mc & Tc & Kc & Step & High & Msg &
(_ & Addr & ret & Mark) & E & (Visit & Arg & Run) & F & Guard & Flow & Tail).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & Words).
pose proof(Yb2 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YcMX bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(Y93 c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya1 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption || reflexivity.
Qed.
End Entry.
End QduT.

Module Qc0t.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC Qbch QciX QzY Qct2 QEr QduT Qa9I Qb9 Qvg QeH Qas QT Qan QaK QGB QaD QQ Qa6 Qab Qai QJ QaW Qac Qaa QN Qaq QdY QG.
Import QVd QFC.
Import QbeF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).


Theorem YigL input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o,
YcM0 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\Y5d en z /\YXl en z /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(Yh guestFn_start_child)en /\
Tables z /\Key z ca /\Yb1 en z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory en a) /\
reached(Yh guestFn_start_child)en YRI z /\
Yp7 o /\evaluate(YRI,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Yihj s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)
as(entry & ca & e & f & z & last & o & Init & Loc & Keys & Reach & At & Me & Te & Ke & Pass & High & Msg & Arg & (ret & Run) & F & Guard & Flow & Tail).
pose proof(YaN _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Ydpv input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ya3n en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(YcMX bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (Yb2 en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x & ev & rec & sender & sp & fp & m & fin0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gl & _).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Y93 en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp(Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(Ya1 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qc0t.

Module QduU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QaVn QVd Qc0t QbeF Qct2 Qa9I Qb9 Qvg Qas QY Qgg QU Qan QaK QZ QFC QaD QQ Qa6 Qab Qai QBe QJ Qac Qaa QN Qaq QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).


Theorem Yihw input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
YcM0 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
Y5d en z /\YXl en z /\Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca /\YiE z(strlit "csnap"::Yfw) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca /\
reached Yz d YRI z /\
Tables z /\Key z ca /\Yb1 en z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last /\
((exists x,r=o /\o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached Yz d YfJ z /\evaluate(YfJ,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(YigL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & Init & Loc & Keys & Hi & At & T & K & Keep & Words & Guard & Flow & Run).
pose proof Init as(x & ev & rec & sender & sp & fp & m & fin & Back & Out & Result & _ & _ & _ & _ & Cm & Kind & Ca &
_ & _ & _ & _ & Scalars & Low & Start & Room & _ & Gl & _ & Target & _).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Route At)Guard)as G.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Guard)as Mz.
pose proof Loc as(Snap & Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Ca|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w & H);exists w;unfold Ya;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(YaAu en z last m o(proj1 Mz)Loc Cm Flow Run)as[Bad|(v & dep & Ret & Cell & Depth & Next & Tail)].
- destruct Bad as(x0 & Err & Same).
destruct Result as[(v & w & V & _)|(ex & _ & R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv & w & _ & R)|(ex & X & _)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(Yn _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End QduU.

Module QcaI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr Qks Qwn Qgg QT QU Qa0 QBe QJ Qac QN.
Open Scope N_scope.


Local Opaque evaluate Yi guestAst.

Theorem YdpE {F} root(start caller endcall:state 64 F)m rv:
code caller=Yi ->Ya caller(strlit "cm")m ->Ya caller(strlit "kind")(n2w 2) ->
reached root start YfJ caller ->
evaluate(YfJ,caller)=(Some(panSem.Return rv),endcall) ->
exists en opened frame ready,reached root start(Yh guestFn_frame_open)en /\
Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 2) /\Yl en=Yl caller /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start Ymh ready /\Yl ready=Yl opened /\locals ready=locals caller /\
evaluate(Ymh,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" Y1y)Ymh,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1y)Ymh)caller)in At.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1y p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1y extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,YavO in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call
(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End QcaI.

Module Qct3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QY Qgg QT QU QQ QJ Qag Qmh QN.
Open Scope N_scope.

 
Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:Yaoz R fs_ok)(s t:state 64 F)rec ret:
R Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold Ymh in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YbjY in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_ && _)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _ <=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) && bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YHX,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\ exists x,Ya u key x).
{
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YHX)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YHX u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem YfKT {F} root(start s t:state 64 F)rec ret:
reached root start Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(creation_resume_marks_R(reached root start)(YdOZ root start fs_ok)s t rec ret). Qed.
End Qct3.

Module Qa09.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QcaI Qct3 QY Qgg QT Qa2 QU QcW QQ Qmn QBe QJ Qac Qag Qmh QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YaAy {F} root(start z t:state 64 F)m ca ev rec sp ret:
mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->
YiE z(strlit "csnap"::Yfw) ->
Ya z(strlit "child_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->
Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start YfJ z ->evaluate(YfJ,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(Yh guestFn_frame_open)en /\Yl en=Yl z /\
Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\Yiq entry cr ev rec(n2w 2)m /\
Yj entry cr 48=panSem.Word sp /\Yj entry cr 72=panSem.Word(n2w 0) /\
Yj entry cr 80=panSem.Word(n2w 0) /\Yj entry cr 88=panSem.Word ca /\
(forall a,~YHY cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(YdpE root start z t m ret(proj1 M)Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y09 en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(Ycnr en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YP _ _ _ _ Open Me)).
assert(Sr:YiE ready(strlit "csnap"::Yfw))by(unfold YiE,Ya;rewrite L;exact Sc).
destruct(YfKT root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yiq.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qa09.

Module QSu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QhC QVc QT Qah Qa2 QZ Qvz QQ Qov QmP QN QdY Qad Qbo QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Lemma YTb(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first ca:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
Yb4 pre bs tx msg fence first ca ->
YmC pre entry bs tx msg fence first /\
Ybu entry bs pl rows n bo arr tx log builder msg fence first /\
Yb4 entry bs tx msg fence first ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R & Ix & Fld & Links)Key.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(Yao key _ C(Yh guestFn_frame_open,pre) (proj1 M)Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(YrL pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yiz pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[QaT.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ refine(Yb2 pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(Yiz pre entry _ _ _ _ _ _ Rt D B K L).
+ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(YbD _ _(Ybw _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
End QSu.

Module QaDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qaj QE3 Qai QcL QBe QJ QaW Qaa QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.


Lemma YVL input ctxt s0 k lower root d z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start root d ->reached root d YfJ z ->
lower<=clock(snd(evaluate(root,d))) ->Y7 z.
Proof.
intros D start U P R Site Time.
pose proof(YaN _ _ _ _ Site)as End.
destruct(evaluate(YfJ,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1 & T2 & T3 & _).
refine(YkX YbKM start z YfJ lower T1 T2 eq_refl eq_refl T3
_ _ _(Yad guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ R Site)_).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- lia.
Qed.
End QaDC.

Module QSv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QY QT QU QcK QcW QZ QbF Qap QQ QiP QgB QoL Qmh QiX Qj4 QN Qad Qaw.
Import Qdd QxG Qko Qj7 QyW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma YTc(s opened entry:S)m ca ev rec child cr:
mapped s ->Y7 s ->Ybd s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yj s m 32=panSem.Word ca ->
Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YHY cr a ->memory entry a=memory opened a) ->
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
Yj entry child 112=panSem.Word m /\Yj entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,Yo s hp ->Yo entry hp) /\
YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w.
Proof.
intros M(hp & fp & sp & (Hp & Fp & Sp) & Ord)Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:YaL s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:YpE s)by(exists rec;exact Prev).
pose proof(YFz s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybo s m 120)Open)as CodeRoom.
destruct(Y3q s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c & [= <-] & Child & _).
pose proof(YFR s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YSh s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybo s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
destruct(YRU s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybo s m 120)CodeRoom(Ybo s m 40)(Ybo s m 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Cell & _).
destruct(YTy s opened ev(n2w 2)m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho & Heap & _).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite Yq in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold Yj;rewrite Above;[exact Cell|rewrite Yq by lia;lia].
- unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i & I & ->);rewrite Yq in A by lia;lia].
- split.
2:{ split.
- destruct(YajI s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybo s m 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite G;exists fp0,sp0;auto.
- destruct(YagO s opened ev(n2w 2)m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_ & _ & _ & _ & Ceiling & _);exact Ceiling)Open)
as(ch & cr0 & [= <-] & _ & C0 & _ & _ & Fresh).
rewrite Cur in C0;injection C0 as <-.
apply(YtZ opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i & I & ->);rewrite !Yq in Later by lia;lia. }
intros q H;unfold Yo in *;rewrite Hp in H;injection H as <-;rewrite G;exact Ho.
Qed.
End QSv.

Module QawR.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qi7 QcZO QaAE Qb9 QT QU Qan Qvz Qnl QbZ Qai QJ Qag Qaa QN Qaq QdY QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Y0m input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\Yb1 s t bs tx msg fence first /\
forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(Yaf3 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca
D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t /\forall a,YA msg 176 a ->memory t a=memory s a)as(H & W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u /\
forall a,YA msg 176 a ->memory u a=memory s a).
refine(YKR input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(fun _ _=>eq_refl))_ _ _ _ Call).
- intros u w Frame(L & Msg).
split;[exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].

intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live & Indexes & Ord & Links) & Msg)F.
split;[exact(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].

intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold YA in In;lia.
- intros en last rv At Fr Ad(L & Msg)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YezX input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Key Opt)as(New & Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End QawR.

Module Qct4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qbif QhC Qbch Qbcf Qb9 QT QBZ QU QaD QQ Qa6 Qab QJ Qaq QdY Qaz Qby QAy QaJe.
Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem YfLl {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yol tx sender \/Yb4 z bs tx msg fence first sender) ->
(Yol tx recipient \/Yb4 z bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ Yb1 z t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,YA msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key /\
(Yol tx key \/Yb4 z bs tx msg fence first key)).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(Ya25 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(YbEH z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(Ya3n z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qct4.

Module Qc0u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QdV QaB QT QU QQ Qn5 QKg Qab QJ QfY Qac Qbs Qnu Qaa QaG QN Ql2 QaO QacX Qach.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Local Definition optional_tail_h:=Ymp(Yh guestFn_get_account_optional).
Theorem YgT2 {F} root(start en result:state 64 F)target rv addr bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(Yh guestFn_get_account_optional)en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->YeR en tx 8 20 target ->
Ya en(strlit "addr")target ->scratchStart<=w2n addr ->YQ3 root start addr ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->
memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail_h en result rv eq_refl Run)as(after & Mark & Tail).
destruct(YaDQ en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra & Next).
pose proof(YalE en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YaeJ en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Ywm)by(unfold Ywm;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yxt _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YaDQ m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm
(Ynf after m tx 8 20 target Fm Next)K2 Write)as(Rz & _).
pose proof(YalE m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YaeJ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ye1K root start z last target v addr bs pl rows n bo arr tx log builder msg fence first
Ms(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Floor Witness Read)as Hb.
rewrite <-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qc0u.

Module QduV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qi7 QbL QhC Qc0u QT QU QcGc Qnl QQ QbZ Qn5 Qc2 Qaf QL2 QJ Qgh Qnu QN QdY QoD QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YigH input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YcL bs key \/Yb4 s bs tx msg fence first key ->
Ya s(strlit "addr")key ->scratchStart<=w2n addr ->
YQ3(Yh guestFn_get_account)s addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yahb input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite Yvf in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yvf;exact(reached_root _ _)).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
pose proof(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tbl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- exact(Yczx _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren) (YdAc en _ _ _ _ _ _ _ _ _ _ _ _ key Ren Sep)Key Floor Witness Get).
- destruct(YkJ s bs tx msg fence first key Own(proj1(proj2 Tbl)))as(Tx & _).
exact(YgT2 _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren) (Ynf s en tx 8 20 key eq_refl Tx)Key Floor Witness Get).
Qed.
End QduV.

Module QcaJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QhC Q2R QawR Qct4 QAs Qb9 QT QBZ QU Qc5 Qqa Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qa22 Qab Qai Qd7 Qaf QJ Qaa QN Qaq QdY QG Qaz Qby Qbo Qam Q1m.
Import QduV Qn5.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YfKf input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Yb4 en bs tx msg fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
R fin /\Yb1 en fin bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->YQ3 move en a ->memory fin a=memory en a) /\
forall a,YA msg 176 a ->memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\Yb1 en x bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->YQ3 move en a ->memory x a=memory en a) /\
forall a,YA msg 176 a ->memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YaZr en fin P value M(conj Live(conj(fun _ V=>V)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Own & Hi & Word);split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(YaoI x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
split;[intros a H W;rewrite(f_equal fst Same:memory y=memory x);exact(Hi a H W)|].
intros a Cell;rewrite(f_equal fst Same:memory y=memory x);exact(Word a Cell).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Own & Hi & Word)Frame Upper _ _;split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ split;[intros X V;exact(proj1(Yxg x y bs tx msg fence first hp top Frame X(Own X V)))|].
split;[intros a H W;rewrite(Upper a H);exact(Hi a H W)|].
intros a Cell;destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
pose proof(Yc7 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a Cell)|unfold YA in Cell;lia].
- intros site args Here x body ls rt r y At(Tables & Own & Hi & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/Yb4 z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\Yb1 z y bs tx msg fence first /\
forall a,YA msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YXk input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(YeA en z y _ _ _ _ _ Oz Keep)|]].
split.
{ intros a H W.
assert(Wz:YQ3 account z a).
{ intros w u val Path Read;exact(W w u val(Yn _ _ _ _ _ _ Seen Path)Read). }
refine(eq_trans _(Hi a H W)).
change(memory y a=memory z a).
pose proof(YigH input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit(path_mapped _ _ _ _ M Seen)Tz)as Watched.
exact(Watched key Safe Addr H Wz Run). }
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
- intros u last rv Seen(Ready & Own & Hi & Word)Run.
assert(Lift:forall key,YcL bs key \/Yb4 en bs tx msg fence first key ->
Yol tx key \/Yb4 u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb2 en u _ _ _ _ _ _ Own K)]. }
destruct(YfLl en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Keep & Upper & Words).
split;[exact New|split;[exact(YeA en u last _ _ _ _ _ Own Keep)|]].
split;[intros a H W;exact(eq_trans(Upper a H)(Hi a H W))|].
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
Qed.
End QcaJ.

Module QS8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QIQ QhC QcaJ QTX Qb9 QNR Qht QeH QY QT Qah Qau Qc5 QZ Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qaa QN Qaq QdY QG Qaz Qby QaT.
Import Qn5.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem Yajf input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybu t bs pl rows n bo arr tx log builder anchor fence first /\
YmC en t bs tx anchor fence first /\
(forall a,scratchStart<=w2n a ->YQ3 move(set_locals ls(dec_clock s))a ->memory t a=memory s a).
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yb4 en block tx anchor fence first key ->
YcL block key \/Yb4 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb2 en m _ _ _ _ _ _ Preserve K)]. }
destruct(YfKf input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR)
(Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables & Keep & High & Words).
split;[exact Tables|split;[|exact High]].
split;[exact(YeA en m t _ _ _ _ _ Preserve Keep)|].
split.
- intros i I.
assert(Cell:YA anchor 176(anchor+n2w i)%w).
{ unfold YA;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yj;rewrite <-(f_equal fst Same:memory m=memory en).
exact(Words _ Cell).
- destruct Tables as(_ & _ & _ & Fields).
split;apply Fields;cbn[QaT.tx_rows List.In];tauto.
Qed.
End QS8.

Module QduW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QhC QS8 QaPh QMx QaNs Qbcg Qb9 Qas QY QT Qdd Qcr Qc5 Qj7 QZ Qap QaE Qaj Qnl QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).




Lemma YifW input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
YcL bs sender ->Yb4 entry bs tx msg fence first recipient ->
Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(Yc1d pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb2 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yajf input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (or_introl A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
refine(Yc07 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Seed Body Flow Cut _
(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yahv input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QduW.

Module QduX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QhC QS8 QblG Qb9 QY QT Qah Qdd Qcr Qeq Qc5 QpG Qia Qj7 QZ Qap QaE Qaj QaNn Qnl QbK QaV QQ QbZ Qo6 Qab Qai QhN QaVe QdW QC6 Qaf QJ Qac Qag Qaa QN QdY QG Qbrn QlK QmS Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yija input ctxt s0 k lower(s t:S)child cr msg out
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YdS(w2n cr)(globals s) ->
YgE s child(cr+n2w 103)%w ->
Ybu s bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yj s msg 16=panSem.Word sender ->Yj s msg 32=panSem.Word recipient ->
YcL bs sender ->Yb4 s bs tx anchor fence first recipient ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMr child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Order Fresh Tables Journal From To Sep Key Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
Yaop child a ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YN _ _(proj1 M)_ _ Rp).
assert(Even:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(YgE(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact Fresh.
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
assert(G:globals en=globals s)by exact(f_equal globals Frame).
assert(W:forall b i,Yj en b i=Yj s b i)by(intros;unfold Yj;now rewrite(f_equal memory Frame:memory en=memory s)).
pose proof(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)Tables)as Te.
pose proof(Yb2 s en _ _ _ _ _ _(Ya1 s en _ _ _ _ _ Frame)Key)as Ke.
destruct(Yajf input ctxt s0 k lower en r z child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Site Body ltac:(lia)Even Fr(eq_trans(W _ _)Ptr)Te ltac:(rewrite G;exact Journal)
(eq_trans(W _ _)From) (eq_trans(W _ _)To) (or_introl Sep) (or_intror Ke)site x args b ls rt At Call Entry o y Eval Good)as(_ & _ & Keep).
assert(Hi:w2n cr<=w2n w)by(destruct Later as[->|H];lia).
refine(Keep w ltac:(lia)_).
intros u v rv Seen Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Call Entry)as Path.
pose proof(YN _ _ Ce _ _ At)as Cx.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx Entry);reflexivity).
rewrite B in Path.
pose proof(Yn _ _ _ _ _ _ Path Seen)as Read.
refine(Yahv input ctxt s0 k en u v rv w lower D U P
(N.le_trans _ _ _ ltac:(exact(N.le_trans _ _ _ Time T)) (Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Site Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yb1j input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(YZQ a Above)Eval Good). }
assert(Watch:forall a,YMr child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia. }
refine(YYN s t child cr a out M Em Ev Cur Fr Gap _
(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Y8i child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YSA;[exact(Y8i child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Ybzw s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(YYN s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(YYN s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QduX.

Module Qc0v.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaG0 Q5W QaIQ QY Qia QcW QZ Qap Qcc QaE QaL QbS QbA QN Qbh QIK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YfJr(s entry t:S)ev rec tail root stack child cr m sp:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YG ev ->w2n rec+104<=w2n ev ->Yn5 s ev rec ->
w2n sp<=w2n rec ->w2n cr+104<=w2n child ->
(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
YD t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
Yiq entry cr ev rec(n2w 2)m ->
Yj entry cr 48=panSem.Word sp ->Yj entry cr 80=panSem.Word(n2w 0) ->
(forall a,YMr child cr a ->memory t a=memory entry a) ->
(forall i,i=72 \/i=80 ->Yj t cr i=Yj entry cr i) ->
YzL s t ev rec /\YaK t child cr((ev,rec)::tail) /\
Yiq t cr ev rec(n2w 2)m /\
(Yj s ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t)).
Proof.
intros Chain Nest Fr Gap Log Cap Fit High Ev Cur(Parent & Prev & Tag & Msg)Mark Zero Seen Extra.
assert(Up:YzL s t ev rec).
{ apply(Yb3L s t ev rec sp Fr Gap Cap Log);intros;apply High;assumption. }
assert(Watch:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i Small Diff;apply Seen.
split;[left;exists i;auto|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(pose proof(w2n_lt child);lia);lia. }
assert(Link:Yiq t cr ev rec(n2w 2)m).
{ pose proof(Watch 0 ltac:(lia)ltac:(lia))as Base;unfold Yj in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yiq;rewrite Base,!Watch by lia;auto. }
split;[exact Up|split].
- refine(conj Ev(conj Cur _)).
refine(spill_child _ _ _ ev rec(n2w 2)m _ _ _(Y4I s t ev rec tail root stack Chain Nest Up)).
+ discriminate.
+ exact Link.
- split;[exact Link|].
intro Cleared.
split.
+ rewrite High;[exact Cleared|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
* rewrite <-(Watch 48 ltac:(lia)ltac:(lia))in Mark.
unfold Y8;unfold Yj in Mark;rewrite Mark;change(w2n sp<=w2n ev);lia.
* left;rewrite <-(Extra 80(or_intror eq_refl))in Zero.
unfold Y8;unfold Yj in Zero;rewrite Zero;reflexivity.
Qed.
End Qc0v.

Module Qc0w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIQ Qb9 QY QZ Qbg QJ QmP QN Qaq QdY Qbl.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YcMZ(a en z t:S)root site bs pl rows n bo arr tx log builder msg fence first m(fp sp:word 64):
reached root a site en ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) ->
Yb1 en z bs tx msg fence first ->
(forall q,YA msg 176 q ->memory z q=memory en q) ->
YmC z t bs tx msg fence first ->
YmC a t bs tx msg fence first.
Proof.
intros Path((hp & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _) & _)Gl Low Outside Keep Words(Pres & Msg & Links).
change(w2n hp<=scratchStart)in Cap.
split.
- intros owns R;apply Pres,Keep.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ Path)
(reached_byte_order _ _ _ _ Path)_ _).
+ intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- split;[|exact Links].
intros i I;rewrite Msg by exact I;unfold Yj.
assert(Small:i<=160)by(cbn in I;lia).
assert(B:w2n(msg+n2w i)%w=w2n msg+i)by(apply Yq;pose proof(w2n_lt hp);lia).
rewrite Words by(unfold YA;lia);apply Outside;left;lia.
Qed.
End Qc0w.

Module QbwO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVd QY Qp2 Qb8 QZ QbF Qap QaE QbA QN.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma Ybfm(s en t:S)ev rec m fp:
YG ev ->w2n rec+104<=w2n ev ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord m) ->
YXl en t ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n m ->w2n m<=w2n rec ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->
Yaw s ev rec ->Yaw t ev rec.
Proof.
intros(_ & Roof & _)Gap Gl Keys Mem Low Hi Keep((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Mem|cbn;tauto]).
split;[|split].
- split;[unfold YD;now rewrite Gev|split;[now rewrite Gcur|split;[unfold Ybd in *;now rewrite Gemp|]]].
destruct Stack as(base & h & cap & old & top & A & H & P & R & D & L & Fit & _ & F & Bot & _).
rewrite Mem in F;injection F as <-.
exists base,h,cap,fp,m;rewrite !Upper by lia.
repeat first[assumption|split|lia].
- destruct Bank as(base & cap & top & A & H & _ & _ & Fit).
exists base,cap,m;rewrite !Upper by lia;exact(conj A(conj H(conj Gsp(conj Hi Fit)))).
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold YD in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold YD;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Keep;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in *.
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
End QbwO.

Module QduY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbKe Q0F QhC QaVn QVd Qc0t QbeF Qct2 Qa9I Qb9 Qvg Qas QY Qgg QU Qan QaK QZ QFC QaD QQ Qa6 Qab Qai QBe QJ Qac Qaa QN Qaq QdY QG.
Import QduU Qa09 QT Qaj QcW Qmh Qb8 Qag.
Import QSu QaDC QSv QIQ Qap Qaw QbF Qad Qbl Qbg.
Import QduW QzY QMx QeH QaW Qj7 Qdd Qnl.
Import QduX Qia QaE.
Import Qc0v Q5W QaIQ QkW QbS Qcc QaL QIK QFO QaNs.
Import Qct0 Qa9G Qc0w.
Import QbwO QaT.
Import Qave.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).


Theorem Yign input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
YcM0 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
Y5d en z /\YXl en z /\Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca /\YiE z(strlit "csnap"::Yfw) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca /\
reached Yz d YRI z /\
Tables z /\Key z ca /\Yb1 en z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last /\
((exists x,r=Some(Exception(strlit "EvmErr")x) /\Yl t=Yl z /\YBf bs tx msg fence first t) \/
(exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\
Yj z m 128=panSem.Word depth /\w2n depth<=1024 /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ya z(strlit "child_mark")sp /\
exists open_en opened child cr entry final out,
(YwT z bs pl rows n bo arr tx log builder msg fence first final /\
Key final ca /\YwT z bs pl rows n bo arr tx log builder msg fence first t /\Key t ca /\
(exists a,reached(creation_body second)h(nonce_tail false)a /\
Yaw a ev rec /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
(forall q,w2n sp<=w2n q ->memory t q=memory a q) /\
YBf bs tx msg fence first a /\YmC a t bs tx msg fence first /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
YzL a t ev rec /\YaK t child cr((ev,rec)::tail) /\
Yiq t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
Yok bs tx msg fence first t)) /\
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
Yj t child 112=panSem.Word m /\Yj t m 32=panSem.Word ca /\
(forall a,YMr child cr a ->memory t a=memory entry a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj entry cr i) /\
(forall a,w2n m<=w2n a ->memory t a=memory z a) /\
YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w) /\
(YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
Yj entry child 112=panSem.Word m /\Yj entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory z a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory z a) /\
(forall hp,Yo z hp ->Yo entry hp) /\
YmC z entry bs tx msg fence first /\Tables entry /\Key entry ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\
reached Yz d(Yh guestFn_frame_open)open_en /\Yl open_en=Yl z /\
Ya open_en(strlit "msg")m /\Ya open_en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\
reached Yz d(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\Yiq entry cr ev rec(n2w 2)m /\
Yj entry cr 48=panSem.Word sp /\Yj entry cr 72=panSem.Word(n2w 0) /\
Yj entry cr 80=panSem.Word(n2w 0) /\Yj entry cr 88=panSem.Word ca /\
(forall a,~YHY cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Yihw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Ca & Sc & Ptr & Low & Bound &
High & Target & Guard & Tbl & K & Keep & Words & Back & Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x & R & Err & Same)|(v & depth & w & R & Ret & Cell & Depth & Reach & Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(Yb2n bs tx msg fence first z t(eq_trans Back Same)_).
destruct Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
Msg0 & _ & _ & _ & _ & _ & _ & _ & FpLow & Ord & Room & Parent & Gl &
_ & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & _ & _ & _ & OldSp & FpAt & Resume & _).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as <-.
destruct(YeK a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z(Ybfm a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia)Hi Stack)Hi _).
refine(YcMZ a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_ & _ & _ & Fields);split;apply Fields;cbn[QaT.tx_rows List.In];tauto.
- right.
pose proof Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
_ & _ & _ & Mark & _ & Off & Size & _ & FpLow & _ & Room & Parent & Gl &
From & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & Sender & _ & _ & OldSp & FpAt & Family).
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
destruct(YeK a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args(strlit "child_mark")_ ltac:(left;reflexivity)Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
rewrite Ret in Eval.
destruct(YaAy Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp
(Args(strlit "out_start")_ ltac:(cbn[Yfw List.map List.In];auto 8)Off)
(Args(strlit "out_size")_ ltac:(cbn[Yfw List.map List.In];auto 8)Size)Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Facts).
exists op,opened,child,cr,entry,final,out.
rewrite <-and_assoc;split.
2: rewrite(f_equal(@Yx _)Back:Yx t=Yx last);exact Facts.
destruct Facts as(Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:Ybd z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YcMX bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper,High by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
pose proof(YifW z bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry final child cr m sender ca out
D U P(Yn _ _ _ _ _ _ Site At)Call TimeE
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To Sender Ke)as Post.
destruct(Yija input ctxt s0 k lower entry final child cr m out
bs pl rows n bo arr tx log builder msg fence first sender ca D U P TimeE
(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To Sender Ke Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
split;[exact Post|split;[exact(Yb2 z final _ _ _ _ _ _(proj1(proj2 Post))K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df,
(YbN _ _ _ _ At),(YbN _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf,
(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(YaPV z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(Yb2 z t _ _ _ _ _ _(proj1(proj2 Pt))K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_ & Launch & Log & Zero & tail & root & stack & Chain & Nest & Save).
split;[exact Launch|].
pose proof(YcMZ a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words(proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough(Done:YzL a t ev rec /\YaK t child cr((ev,rec)::tail) /\
Yiq t cr ev rec(n2w 2)m /\
(Yj a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up & Ch & Lk & Out);destruct GuardHeap as(Reserv & MsgKeep & _).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep(Out Zero)))))). }
refine(YfJr a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H
_ _ Record SavedMark Output _ _).
- unfold YD;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold Yj;rewrite Memory;exact Extra. }
unfold YD;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold Yj;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold Yj;rewrite Above;[exact Target|rewrite Yq by lia;lia]|].
split;[now rewrite Memory|split;[unfold Yj;rewrite Memory;exact Extra|]].
exact(conj Above(conj Order Fresh)).
Qed.
End Entry.
End QduY.

Module QciY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIQ QbKe Q0F QhC QduY Qa4n Qa9G QFO Qvg QaIQ Qas QY QT Qan QcW QaK QZ Qa1 Qcc Qaj QaL Qnl QaD QQ Qa6 QbS Qab Qai QJ QaW Qac Qaa QN QdY QG QIK.
Import Qave.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).


 
Definition YcMN(h t:S)second(r:option(result 64)):Prop:=
exists v a ev rec tail root stack child cr m ca,
r=Some(panSem.Return v) /\
reached(creation_body second)h(nonce_tail false)a /\
YBf bs tx msg fence first a /\
YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
YzL a t ev rec /\YmC a t bs tx msg fence first /\
YaK t child cr((ev,rec)::tail) /\
Yiq t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
Yj t child 112=panSem.Word m /\Yj t m 32=panSem.Word ca /\
w2n child+280<=w2n(m+n2w 32)%w /\
Tables t /\Key t ca /\~YcL bs ca /\Yok bs tx msg fence first t.

Theorem YfLg input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
~YBf bs tx msg fence first t ->mapped h ->YaTb s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
YcMN h t second r.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(Yign s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound &
_ & _ & _ & _ & _ & _ & _ & _ & [(ex & _ & _ & L)|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & (Tb & _) & K &
(a & Earlier & _ & _ & _ & _ & Launch & Heap & tail & root & stack & Chain & Nest & Up & Ch & Link & Output & Saved) &
_ & _ & Child & Target & _) & (_ & _ & _ & Room & _) & _)]).
- contradiction.
- exists w,a,ev,rec,tail,root,stack,child,cr,m,ca.
refine(conj R(conj Earlier(conj Launch(conj Chain(conj Nest(conj Up(conj Heap(conj Ch _)))))))).
refine(conj Link(conj Output(conj Child(conj Target(conj _(conj Tb(conj K _))))))).
+ rewrite Yq by lia;lia.
+ exact(conj(Ydpg t bs tx msg fence first ca K)Saved).
Qed.

Definition Ydpk op(h t:S)r:Prop:=
Ydht s bs pl rows n bo arr tx log buf address msg fence first lo op h t r /\
((op=240 /\YcMN h t false r) \/ (op=245 /\YcMN h t true r)).

Theorem Yhem input ctxt s0 k sys lower kb y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yxq s y(Ydht s bs pl rows n bo arr tx log buf address msg fence first lo) ->
Yxq s y Ydpk.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Case & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Case _)End))))))))).
destruct Case as(_ & Lost & Cases).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(YaN _ _ _ _ Hit)as Clock.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)as Mh.
destruct Cases as[(Op & Loss)|(Op & Loss)];rewrite Op in Path.
- left;exact(conj Op(YfLg input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss)).
- right;exact(conj Op(YfLg input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss)).
Qed.
End Entry.
End QciY.

Module QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkh QhC Qaf6 Qb9 QY QaE Qnl Qbp QeR Qac Qnu QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.







 
Section Target.
Context(bs tx msg fence first:word 64).
Definition Ycv(s:S)addr:Prop:=
YcL bs addr \/Yb4 s bs tx msg fence first addr.

Definition Ycx(s:S)ev:Prop:=
exists pm addr,Yj s ev 112=panSem.Word pm /\Yj s pm 32=panSem.Word addr /\
Ycv s addr /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

Lemma YgNz s ev:Yxz s ev msg bs ->Ycx s ev.
Proof.
intros(pm & addr & P & A & K & L);exists pm,addr;exact(conj P(conj A(conj(or_introl K)L))).
Qed.

Lemma Yk7 s t addr:
YeG s t bs tx msg fence first ->Ycv s addr ->Ycv t addr.
Proof.
intros Pass[K|K];[now left|right;exact(YQl s t bs tx msg fence first addr Pass K)].
Qed.

Lemma YvE s addr:
Ycv s addr ->YbS s bs tx ->
YcL bs addr \/
(YeR s tx 8 20 addr /\YeR s bs 72 20 addr).
Proof.
intros[K|K]Ix;[now left|right;exact(YkJ s bs tx msg fence first addr K Ix)].
Qed.

Lemma YfS s t ev:
Yl t=Yl s ->Ycx s ev ->Ycx t ev.
Proof.
intros Eq(pm & addr & P & A & K & L);exists pm,addr.
unfold Yj;rewrite(f_equal memory Eq:memory t=memory s).
refine(conj P(conj A(conj _ L))).
destruct K as[K|K];[now left|right].
exact(Yb2 s t bs tx msg fence first addr(Ya1 s t _ _ _ _ _ Eq)K).
Qed.

Lemma YaQM s t ev:
YeG s t bs tx msg fence first ->Yk1 s t ev msg ->
Yj t ev 112=Yj s ev 112 ->Ycx s ev ->Ycx t ev.
Proof.
intros Pass(Low & High)Slot(pm & addr & P & A & K & L);exists pm,addr.
refine(conj(eq_trans Slot P)(conj _(conj(Yk7 s t addr Pass K)L))).
destruct L as[->|Above];[exact(eq_trans Low A)|exact(eq_trans(High _ Above)A)].
Qed.
End Target.
End QeD.

Module QcHJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QbX1 QaW0 QciY Qa4n QaLQ Qaf6 QeD Quw Qas QY QaK QaE Qac Qag QN QdY.
Import Qave Qa5w.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma Yku8 bs tx msg fence first pl rows n bo arr log buf h t second r:
YcMN bs pl rows n bo arr tx log buf msg fence first h t second r ->
forall ev,YD t ev ->Ycx bs tx msg fence first t ev.
Proof.
intros(v & a & p & rec & tail & root & stack & child & cr & m & ca &
_ & _ & _ & _ & _ & _ & _ & (Act & _) & _ & _ & P & A & Top & _ & K & _)ev E.
unfold YD in E;rewrite Act in E;injection E as <-.
exists m,ca;exact(conj P(conj A(conj(or_intror K)(or_intror Top)))).
Qed.

Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).



Definition Yc34(x:S):Prop:=
(forall ev,YD x ev ->Ycx bs tx msg fence first x ev) /\
YfO x tx /\Yok bs tx msg fence first x /\YwM x.

Lemma YfI7 h t second r y:
YcMN bs pl rows n bo arr tx log buf msg fence first h t second r ->
((exists v,r=Some(panSem.Return v) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->
Yc34 y /\~(forall ev,YD y ev ->Yxz y ev msg bs).
Proof.
intros Switch End.
pose proof(Yku8 bs tx msg fence first pl rows n bo arr log buf h t second r Switch)as Target.
destruct Switch as(v & a & p & rec & tail & root & stack & child & cr & m & ca &
R & _ & (_ & _ & _ & Links) & C & Nest & (High & Keep & _ & Slots) &
(_ & _ & Marks) & Ct & (_ & _ & _ & Link) & _ & Child & Addr & _ & _ & _ & Bad & Saved).
destruct End as[(_ & _ & Same)|(ex & z & u & E & _)];[|congruence].
assert(G:globals y=globals t)by exact(f_equal globals Same).
split.
- split.
+ intros ev Active;apply(YfS bs tx msg fence first t y ev Same).
apply Target;unfold YD in *;now rewrite <-G.
+ split.
* exact(Y3O t y tx(f_equal(@Yx _)Same)(f_equal memaddrs Same)(f_equal be Same)Marks).
* split;[exact(YH0 bs tx msg fence first t y Same Saved)|].
apply(creation_frame t y Same).
refine(YdpM a t p rec tail root stack child cr C Nest Ct _(Slots 112 ltac:(cbn;tauto))_ Links).
-- intros q([(i & Small & ->)|Above] & _);[apply Keep;lia|exact(High q Above)].
-- intros _;now rewrite Child,Link.
- intros Old.
destruct(Old child ltac:(unfold YD;rewrite G;exact(proj1 Ct)))as(pm & key & P & A & Sep & _).
unfold Yj in P,A,Child,Addr;rewrite(f_equal memory Same:memory y=memory t)in P,A.
rewrite Child in P;injection P as <-;rewrite Addr in A;injection A as <-;contradiction.
Qed.

Lemma YkuW y:
Yxq s y(Ydpk s bs pl rows n bo arr tx log buf address msg fence first lo) ->
Yc34 y /\~(forall ev,YD y ev ->Yxz y ev msg bs).
Proof.
intros(pc & b & h & t & r & _ & _ & _ & _ & _ & _ & _ & _ & (_ & [(_ & A)|(_ & A)]) & End).
- exact(YfI7 h t false r y A End).
- exact(YfI7 h t true r y A End).
Qed.
End Entry.
End QcHJ.

Module Qbgl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QhC Quj QeD Qb9 Qave Qa5w QTz QaIQ Qcj QY QZ Qf7 Qcc QaL QbS Qkv Qac QbA Qbh Qvk QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Saved.
Context(bs tx msg fence first:word 64).
Definition YSq(s:S):Prop:=
forall rec p,YwV s rec p ->
Ybic s bs tx msg fence first p rec /\Ycx bs tx msg fence first s p.

Lemma Ykv9 s:Yok bs tx msg fence first s ->YSq s.
Proof.
intros Old rec p E;destruct(Old rec p E)as(R & T);exact(conj R(YgNz bs tx msg fence first s p T)).
Qed.

Lemma Ykv8 s t:Yl t=Yl s ->YSq s ->YSq t.
Proof.
intros Frame Keep rec p(ev & top & tail & (A & B & Ch) & Edge).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaK s ev top tail)by exact(conj A(conj B(Yim t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L & Out & Res) & Target).
split.
- split;[exact(Ym7 s t p msg M L)|split;[now rewrite M|exact(Ysf s t _ _ _ _ _ _ Frame Res)]].
- exact(YfS bs tx msg fence first s t p Frame Target).
Qed.

 
Lemma YgM9(s t:S)ev top tail root stack:
YaK s ev top tail ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
YoX s t ev ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
YSq s ->forall rec p,List.In(rec,p)(saved_pairs top tail) ->
Ybic t bs tx msg fence first p rec /\Ycx bs tx msg fence first t p.
Proof.
intros Cs N Full Hi Pres Msg Output Old rec p Edge.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(Yatz root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold Ybf,Y8 in Links |- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(YeP4 s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)];apply Hi;
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|split;[|exact Place]]].
+ destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
+ destruct Key as[K|K];[now left|right;exact(Yb2 s t bs tx msg fence first addr Pres K)].
Qed.
Theorem YgM7(s t:S)ev top tail root stack:
YaK s ev top tail ->YaK t ev top tail ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
YoX s t ev ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
YSq s ->YSq t.
Proof.
intros Cs(At & Bt & Ct)N Full Hi Pres Msg Output Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(Ylb t ev top _ Ct _ Ch)as Eq;injection Eq as <-.
exact(YgM9 s t ev top tail root stack Cs N Full Hi Pres Msg Output Old rec p Edge).
Qed.

Lemma YgNu(s t:S)ev top tail root stack child next:
YaK s ev top tail ->YaK t child next((ev,top)::tail) ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
YzL s t ev top ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
Ybic t bs tx msg fence first ev next ->Ycx bs tx msg fence first t ev ->
YSq s ->YSq t.
Proof.
intros Cs(At & Bt & Ct)N Full(Hi & Keep & _ & Slots)Pres Msg Ready Loc Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(Ylb t child next _ Ct _ Ch)as Eq;injection Eq as <-.
destruct Edge as[New|Edge];[injection New as <- <-;exact(conj Ready Loc)|].
refine(YgM9 s t ev top tail root stack Cs N Full Hi Pres Msg _ Old rec p Edge).
intros parent I Out.
destruct(Yatz root stack ev top tail top parent N I)as(prev & InP & Fit & _).
destruct(Ylf _ _ _ _ _ N parent prev InP)as(Gap & _ & Roof & _).
change scratchEnd with 2965299200 in Roof.
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)].
- apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- apply Keep;cbn in Off;lia.
Qed.
End Saved.
End Qbgl.

Module Q4v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.

Import SourceSemantics.

Import Qma QGw QhC QbX1 QaW0 Qa9G QcHJ Qbgl QeD Qb9 QGm Qa5w QaIQ Quw Qcj QY Qgw Qia QZ Qf7 Qcc QaE QaL QbS Qcf Qac QbA QN Qjp Qvk QnQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition Yek bs tx msg fence first(s:S):Prop:=
(forall ev,YD s ev ->Ycx bs tx msg fence first s ev) /\YfO s tx /\
YSq bs tx msg fence first s /\YwM s.

Lemma YmY bs tx msg fence first(s t:S):
Yl t=Yl s ->Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros Frame(Loc & Marks & Saved & Links).
refine(conj _(conj(proj2(Ygl s t tx msg Frame)Marks)
(conj(Ykv8 bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YD in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
exact(YfS bs tx msg fence first s t ev Frame(Loc ev Act)).
Qed.


Lemma YgNa bs tx msg fence first s:
Yc34 bs tx msg fence first s ->Yek bs tx msg fence first s.
Proof.
intros(T & L & P & C);exact(conj T(conj L(conj(Ykv9 bs tx msg fence first s P)C))).
Qed.

Lemma YgNp bs tx msg fence first s:
YBf bs tx msg fence first s ->Yek bs tx msg fence first s.
Proof.
intros(T & L & P & C);apply YgNa.
exact(conj(fun ev A=>YgNz bs tx msg fence first s ev(T ev A))(conj L(conj P C))).
Qed.

Lemma YgNo(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
Ya0 t ev rec ->YdV s t ev rec ->
Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
YSq bs tx msg fence first s ->YSq bs tx msg fence first t.
Proof.
intros C N Full(Et & Ct & _)Obs Pres Msg Words Saved.
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgM7 bs tx msg fence first s t ev rec tail root stack C
(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(Yatz root stack ev rec tail rec p N Edge)as(prev & I & Fit & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Above & _ & Top & _).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)].
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+ apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Words;cbn in Off;lia.
Qed.

Lemma Y6n(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
Ya0 t ev rec ->YdV s t ev rec ->
Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
Yj t ev 112=Yj s ev 112 ->(YfO s tx ->YfO t tx) ->
Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc & Marks & Saved & Links).
pose proof St as(A & B & _).
refine(conj _(conj(Mark Marks)(conj
(YgNo s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(YaUp s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YD in E,A;rewrite A in E;injection E as <-.
destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj _ Place))).
2:{ destruct K as[K|K];[now left|right;exact(Yb2 s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem YkwJ(s t:S)ev top tail root stack child next bs tx msg fence first:
YaK s ev top tail ->YaK t child next((ev,top)::tail) ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
Ybf s ev msg ->Ycp s ev top ->Yjs s bs tx msg fence first ev ->
YzL s t ev top ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(YfO s tx ->YfO t tx) ->
holds(suspended_output ev next)(memory t) ->Ycx bs tx msg fence first t child ->
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40) ->
Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag(Loc & Marks & Saved & Creation).
pose proof Up as(Hi & Keep & _ & Slots).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Obs:YdV s t ev top).
{ intros a([(i & Small & ->)|High] & _);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj(Mark Marks)(conj
(YgNu bs tx msg fence first s t ev top tail root stack child next C Ct N Full Up Pres Msg _ _ Saved)
(YdpM s t ev top tail root stack child next C N Ct Obs(Slots 112 ltac:(cbn;tauto))Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold YD in E,A;rewrite A in E;injection E as <-;exact Target.
- refine(conj _(conj Out(Yd0K s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybf,Y8 in Links |- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(Yb2 s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Q4v.

Module QciZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.

Import SourceSemantics.

Import QbzF Qa4n Qa9G QaXW Qpx Q4v Qa8r QY Qgw Qia QaK QZ Qf7 Qcc QaE QQ QbS Qac Qov QmP QN Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).




 
Lemma YgNv(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->
Yj t ev 112=Yj s ev 112 ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros(((B & Xs) & _) & (owns & Rt & _) & _)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold YD in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaK s ev rec tail).
{ exact(conj A(conj C(Yo4 t s ev rec _ _ Spill
(proj1(Ypi _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:YxP s tail).
{ refine(Yd1D t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(Y6n s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr
(YeEy s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(Yiz s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

Lemma Yc37(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yvh ev rec s t ->Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros Post A C((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(YgNv start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma YgMY(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl t=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
Yek bs tx msg fence first s ->Yek bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YaMQ start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev & rec & A & C & W).
exact(Yc37 start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.

Lemma Ykvw(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->YSr x y ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
let P:=Yek bs tx msg fence first in
P x ->~P y ->Yxq x y(fun _ h t _=>P h /\~P t).
Proof.
intros M Launch Post P Good Bad.
destruct(YeEe x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(YmY bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- exact(YmY bs tx msg fence first t y Fin Ok).
- exact(YgMY start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(YP _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
exact Lost.
Qed.
End QciZ.

Module Qaw8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qma Qkh QbXO Qbt8 QaE4 Qaf6 QSD QeD Qxq QY QT QU QZ Qap QaE QaM QQ Qbp Qac QN QdY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Definition YaQJ(h pre:S)ev bs tx msg fence first:Prop:=
exists pm addr,Yj h ev 112=panSem.Word pm /\
YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\Yj pre pm 32=panSem.Word addr /\
Ycv bs tx msg fence first pre addr.

Lemma YXZ(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:
YG ev ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->
Ycx bs tx msg fence first s ev ->Yk1 s pre ev msg ->
YeG s pre bs tx msg fence first ->YaQJ h pre ev bs tx msg fence first.
Proof.
intros(Lo & Hi & _)E Tables(pm & addr & Ptr & Field & Key & Loc)(Low & High)Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:Yj pre pm 32=Yj s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yj in *;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _(conj Field(conj Field(Yk7 bs tx msg fence first s pre addr Pass Key))))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply Yab3;lia|right;lia].
Qed.

Definition YeWP(pre u:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first,
Ybu pre bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
(forall to,Ya u(strlit "to")to ->Ycv bs tx anchor fence first pre to) /\
(exists pm,Ya u(strlit "msg")pm /\
forall sender,Yj pre pm 32=panSem.Word sender ->Ycv bs tx anchor fence first pre sender).

Theorem YWw(h pre u:S)ev f tgt bs pl rows n bo arr tx log builder anchor fence first:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YG ev ->YD h ev ->
caller_path YbU tgt u(Yh f)h ->Ybu pre bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YaQJ h pre ev bs tx anchor fence first ->YeWP pre u.
Proof.
intros Kind M Fr Ev Path Tables J(pm & addr & Ptr & Safe & Old & New & Key).
assert(A:Ydyg h u ev).
{ destruct Kind as[->| ->].
- exact(YbZL h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(YbZL h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p & to & P & Msg & To & Cases).
rewrite Ptr in P;injection P as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _(ex_intro _ pm(conj Msg _))))).
- intros w W;unfold Ya in W,To;rewrite To in W;injection W as <-.
destruct Cases as[->|Field];[left;exact(Yeux ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as <-.
- intros w W;rewrite New in W;now injection W as <-.
Qed.
End Qaw8.

Module Qbgm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qbrv QbX8 QbX5 QLy QaPg QbKc Qbru QbGM Q8v QJ3 QWp QarQ QSD Qaxv Qaw8 QeD QKJ Qa9H Qbua QaAU QUK Qvg Qadi Qas QY Q44 QT Qah QU Qkb Qau Qel Qb8 Qan QaK QZ Qap Qak QaE QbQ Qaj QaD Qhk QhE QawO QbY QUu Qbr Qkl QQ Qa6 QeV QOR Qab Qai Qao QJ Qac Qaa Qjr QN QG Qhz Qam Qaw.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YaQI(h x:S)ev bs tx msg fence first site args p ls rt:
mapped h ->YD x ev ->
reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->YaQJ h x ev bs tx msg fence first ->
Yj x ev 112=Yj h ev 112 ->
exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr.
Proof.
intros M Ev At Here(vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key)Cell.
destruct Ydgn as(Sp & Prev & Mark & Args).
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark YbBA YVq _ Sp h x site(proj1 M)At Site)as Path.
destruct(YgEV _ _ _ _ Path _ Prev)as(y & To).
destruct(YS3 _ _ _ _ _ _ _ _ To eq_refl)as(v & Read & Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:Ya x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(YD y ev)in Ev;change(Yj y ev 112=Yj h ev 112)in Cell.
unfold Yf3,Ya7 in Read;cbn[eval]in Read;rewrite(Ydy y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold Yj in Cell;rewrite Cell in Read;injection Read as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(Ycgy _ _ _ _ _ Path)in Args.
assert(A:args=[YRW]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_ & <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YbNc input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YaQI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Ydxy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
Theorem Ykve input ctxt s0 k sys lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->Ydpq s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Fresh.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(YfJ1 s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch
(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).
exact(conj Lz W).
Qed.
Theorem YgM4 input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(Ykve
input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(Yn _ _ _ _ _ _ Dispatch Handler)
U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(YfxR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))
Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qbgm.

Module QcaK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qkh QaVm QaG0 Qc0h Quj Qug QbpA Q5W Qc0i QaYT Qpx QWp QSD QblF Qbgj Qbgk QbX7 Q4v QeD Q8M QaIP Qb9 QGm Q8N QUK Qvg Q8y QaIQ QaMZ Quw QdA Qas Qcj QY QT Qia Qb8 Qan QaK Qa1 Qap Qf7 Qcc QaE Qgx QbQ Qaj QaL QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai Qcf QJ Qac QkZ Qaa QN QG Qbh Qaz Qjp Qj3 Qvk Qad Qeu Qaw.
Open Scope N_scope.


Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yb7X(pre t:S)bs tx msg fence first:Prop:=
exists ev rec tail child next,
YaK pre ev rec tail /\YaK t child next((ev,rec)::tail) /\
YzL pre t ev rec /\Yb1 pre t bs tx msg fence first /\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj pre msg i) /\
YfO t tx /\holds(suspended_output ev next)(memory t) /\
Ycx bs tx msg fence first t child /\
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40).

Lemma YeWU(s pre t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->Ybf s ev msg ->Ycp s ev rec ->
Yjs s bs tx msg fence first ev ->
Ya0 pre ev rec ->YzL s pre ev rec ->
YeG s pre bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->
Yek bs tx msg fence first s ->
Yb7X pre t bs tx msg fence first ->Yek bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log(A & B & _)Up Pres Msg Old
(p & r & fs & child & next & (A' & B' & Ch) & Ct & Up' & Pres' & Msg' & Marks & Out & Target & Tag).
unfold YD in A;rewrite A in A';injection A' as <-;rewrite B in B';injection B' as <-.
assert(Sp:spill_chain pre ev rec((ev,rec)::tail)).
{ refine(Yo4 s pre ev rec _ _(proj2(proj2 C)) (proj1(Ypi _ _ _ _ _ N))_).
intros a([(i & Small & ->)|Hi] & _).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(Ylb _ ev rec _ Sp _ Ch)as Eq;injection Eq as <-.
exact(YkwJ s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log
(YbaM s pre t ev rec Up Up')
(YeA s pre t _ _ _ _ _(Y0f _ _ _ _ _ _ _ Pres)Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks)Out Target Tag Old).
Qed.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


 
Definition YgNh(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=244 \/op=250) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
Yek bs tx msg fence first pre /\
Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(Yh(Yaz op))h Ybm en ->
Yn5 en ev rec ->YaTV en t ev rec tail root stack ->YaS3 en t ev rec tail) /\
(forall en t rv,YdU h ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))h Ybm en ->Y8o en ev)) /\
(forall t,Yb7X pre t bs tx msg fence first ->Yek bs tx msg fence first t).

Lemma Yktp input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->YgNh(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YaYx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ya7H(dec_clock x)bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(Yaz op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>Yb8j input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(YeVi(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre(Yaz op)r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))
as((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Y6n(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+ destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+ split.
* intros en t R Log Entry.
exact(Ydm2 input ctxt s0 k en t ev rec tail root stack D
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
* intros en t rv Range Body R.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YD h ev)by(change(YD(Yl h)ev);now rewrite H).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);now rewrite H).
assert(Gh:Y7 h)by(change(Y7(Yl h));now rewrite H).
refine(YgJT op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(YghX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h z(Yaz op)None ev rec kb Kind Origin H Cut Logic.I
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup
(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ & LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yj;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(YeWU(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QcaK.

Module Qa9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QIQ QaG0 QDj QLy QhC Quj Qug QaeS Q5W Qpx QWp QSD Qaxv Qbgm Qaw8 Q4v Qbgl QcaK QKJ QaIP Qb9 QGm Q8N Qvg Q8y QaIQ QaMZ Quw QdA Qas Qcj QY QT Qel Qb8 Qan QaK QZ Qa1 Qap Qf7 Qcc QaE Qaj QaL QuH QaD Qpb QhE Qbr Qkl QQ QbS Qab Qai QJ Qac QbA Qaa QN QdY QG Qaz Qvk Qad Qeu Qaw Qa7.
Open Scope N_scope.



Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Yb7V(x:S):Prop:=
forall t child next,YaK t child next((ev,rec)::tail) ->
YzL x t ev rec ->Yb1 x t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj x msg i) ->
holds(suspended_output ev next)(memory t) ->YSq bs tx msg fence first t.

Lemma Ykwb(s x:S):
Yb7V s ->YzL s x ev rec ->
Yb1 s x bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj x msg i=Yj s msg i) ->
Yb7V x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(YbaM s x t ev rec Up Up')
(YeA s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.

Lemma Ykwc s root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->Ybf s ev msg ->Ycp s ev rec ->
Yjs s bs tx msg fence first ev ->
Yek bs tx msg fence first s ->Yb7V s.
Proof.
intros C N Full Links Packet Log(Loc & _ & Saved & _)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi & Keep & _ & Slots).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YgNu bs tx msg fence first s t ev rec tail root stack child next C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(Yd0K s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybf,Y8 in Links |- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(Yb2 s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Push.

Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Definition YasR(s h pre:S)second:Prop:=
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
Yek bs tx msg fence first pre /\
(YaQJ h pre ev bs tx msg fence first /\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre /\
YzL s pre ev rec /\
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) /\
Yb7V bs tx msg fence first ev rec tail s)) /\
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre /\
(forall prior,evaluate(Qaxv.creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\
(forall post,YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
Yek bs tx msg fence first post) /\
(forall post z,YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
Yaw z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->
YmC post z bs tx msg fence first ->
Yek bs tx msg fence first z) /\
(forall t,Yb7X pre t bs tx msg fence first ->Yek bs tx msg fence first t).

Definition Ybjg(s:S):Prop:=
forall d second h pre r,
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->
YaU r ->
YasR s h pre second.

Lemma Ycxr input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
Ybjg(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs
d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yel ev rec' watch ->
Yen ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->
YeQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
QKJ.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(YgM4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YjR(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Y6n(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YXZ(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres). }
split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(Ykwc bs tx msg fence first ev rec tail(dec_clock x)root stack
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(YgM4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _)RecPost Fields.
refine(Y6n(dec_clock x)post ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_
(Y0f _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i & Small & ->)|Above] & Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YTN pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _)
RecPost Fields Sz HiZ(KeepZ & MsgZ & MarksZ).
refine(Y6n(dec_clock x)z ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_
(YeA _ _ _ _ _ _ _ _(Y0f _ _ _ _ _ _ _ Reg)KeepZ)
_ _ _(fun _=>MarksZ)Old).
- intros q([(i & Small & ->)|Above] & Ne).
+ refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+ exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YTN pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yq by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;
change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(YeWU(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qa9J.

Module QduZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 Qbe QjY QHw QcGW QaCM QLW Qb9 QeL QT QU QxC Qy3 QZ QaE Qcw Qij Qnf QQ QbS Qer QhY QjK Qd9 Qao QJ Qag Qbs Qi8 QmP QN Qa3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import ListNotations.
Lemma Yj2J {F}(m d:state 64 F)ev args:
mapped m ->YD m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
globals d=globals m /\forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay.
destruct(YcW m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qy3.charge_lookup)as ->.
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)(proj1(YI8(set_locals ls(dec_clock m))z ev v A Run)))|].
intros x H1 H2;rewrite(f_equal(@memory 64 _)Eq:memory d=memory z).
exact(proj2(YI8(set_locals ls(dec_clock m))z ev v A Run)x H1 H2).
Qed.

Lemma Yitn {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site f args ->
List.In f YLi ->
exists d,mapped d /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
Ya d(strlit "beneficiary")(ev+n2w 240)%w /\
Yb1 h d bs tx msg fence first /\ (forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h YamF d /\lreach YamF d site x.
Proof.
intros M B At Here Kind.
apply Yew in At;destruct At as[[-> _]|[No|(s & Stat & Pop)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms & Bs);clear Ck end.
apply Yhi in Pop;destruct Pop as[[-> _]|(p & ls & rt & v & z & En & Call & Sh & Rt & Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(YfPq s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var(strlit "bv")v(set_locals(locals s)z))in *.
assert(M1:mapped u)by exact(YP _ _ _ _ Call Ms).
apply Yhi in Mask;destruct Mask as[[-> _]|(p1 & ls1 & rt1 & v1 & z1 & En1 & Call1 & Sh1 & Rt1 & Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YfPm u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2 & ->).
set(w:=set_var(strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in *.
assert(M2:mapped w)by exact(YP _ _ _ _ Call1 M1).
apply Yhi in Read;destruct Read as[[-> _]|(p2 & ls2 & rt2 & v2 & z2 & En2 & Call2 & Sh2 & Rt2 & Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YAp w z2(strlit "is_warm_address")_ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2)En2 Call2)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D & _ & Byte & _).
apply Qnf.lreach_dec in Gas;destruct Gas as[[-> _]|(cost & Cost & Ax)];[contradiction|].
set(y:=set_var(strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in *.
assert(My:mapped y)by exact(YP _ _ _ _ Call2 M2).
assert(Eq:Yx y=Yx w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(Y2J o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:Ya y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold Ya,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply Yew in Ax;destruct Ax as[[-> _]|[No|(m & Adj & Debit)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm & Bm);clear Ck end.
assert(Am:Ya m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold Ya;rewrite(YeV(strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity)None m Adj(or_introl eq_refl));exact Ay end. }
apply Yew in Debit;destruct Debit as[[-> _]|[No|(d & Pay & Next)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md & Bd);clear Ck end.
assert(Ad:Ya d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold Ya;rewrite(YeV(strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity)None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h YamF d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as <-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p YamF);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _(lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(Yac _ _ _ _(lrs _ _ _ _ _ _ P5(l_seqr p YamF m d Pay)))
end end end. }

destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:YD s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:YD u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:YD m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
destruct(YZU s ev(strlit "stack_pop") []1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I)as(PopG & PopW).
destruct(YZU u ev(strlit "to_address_masked")_ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I)as(MaskG & MaskW).
assert(Hs:Yx s=Yx h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(Ydf _(YbP 8)q ltac:(vm_compute;reflexivity)h s _(proj1 M)Stat)end. }
assert(Hm:Yx m=Yx y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(Ydf _(YbP 8)q ltac:(vm_compute;reflexivity)y m _(proj1 My)Adj)end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yj2J m d ev _ Mm Em Pay)as(PayG & PayW).
assert(Gd:globals d=globals h).
{ rewrite PayG,(f_equal snd Hm:globals m=globals y),(f_equal snd Eq:globals y=globals w).
exact(eq_trans MaskG(eq_trans PopG(f_equal snd Hs))). }
pose proof(f_equal fst Hm:memory m=memory y)as MemM.
pose proof(f_equal fst Hs:memory s=memory h)as MemS.

assert(Keep:forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc).
{ intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:YKO ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(PayW loc(Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),MemM.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),MemS;reflexivity. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _(conj Keep(conj Path Next)))))).
intros owns Rtable;apply(Yiz h d bs tx msg fence first owns Rtable).
- exact(eq_trans(proj2 Md)(eq_sym(proj2 M))).
- destruct(evaluate_invariants _ _ _ _ Stat)as(_ & _ & S0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & S1 & _).
destruct(evaluate_invariants _ _ _ _ Call1)as(_ & _ & S2 & _).
destruct(evaluate_invariants _ _ _ _ Adj)as(_ & _ & S3 & _).
destruct(evaluate_invariants _ _ _ _ Pay)as(_ & _ & S4 & _).
exact(eq_trans S4(eq_trans S3(eq_trans Byte(eq_trans S2(eq_trans S1 S0))))).
- intros;now rewrite Gd.
- intros;apply Keep;now left.
Qed.
End QduZ.

Module QE0.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QhC QbOH QHw QbS9 QcZK QduZ QaCM QeD QbwH QbwI Qb9 Qiw QdP QY QT Qah QU Qce QxC Q7G Qan QZ QaE Qhk Qay3 Qnf QQ Qa6 QbS Qab Qai Qbq QjK Qao QJ Qac Qag Qbs Qi8 Qaa QN Qa3 QG QcZ Qhz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgF(s t:S)bs tx msg fence first addr:
Yb1 s t bs tx msg fence first ->Ycv bs tx msg fence first s addr ->
Ycv bs tx msg fence first t addr.
Proof.
intros Pass[K|K];[now left|right;exact(Yb2 s t bs tx msg fence first addr Pass K)].
Qed.

Lemma Ykvn(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->
lreach opcode h site x ->YJ site f args ->List.In f(List.tl YLi) ->
exists y key,mapped y /\YdG y bs pl rows n bo arr tx log builder msg fence first /\
Ya y(strlit "beneficiary")(ev+n2w 240)%w /\Ya y(strlit "originator")key /\
Ycv bs tx msg fence first y key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B(pm & key & Ptr & Cell & Key & Loc)Floor At Here In.
destruct(Yitn h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Paid & Keep & Path & Next).
unfold YamF in Next.
apply Yew in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(YP _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N & (_ & _ & Obs) & ((Act & _) & R & _) & LH).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Eu:YD u ev).
{ unfold YD in *.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(Yao _ _(proj1 active_writer_table)(q,d)(proj1 Md)eq_refl None u Warm);exact Act end. }
assert(Post:Yb1 d u bs tx msg fence first /\YdG u bs pl rows n bo arr tx log builder msg fence first /\
Ya u(strlit "beneficiary")(ev+n2w 240)%w /\Yj u msg 32=Yj d msg 32 /\
(forall p,w2n Yy<=w2n p ->memory u p=memory d p)).
{ destruct(Yano _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(YcW d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(YcOm d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split.
{ apply(YeA d z u bs tx msg fence first);[|exact(Ya1 z u bs tx msg fence first End)].
pose proof Md as Mx;pose proof Bd as Bx;pose proof Ad as Addr;rename x into laterx;rename Call into WarmCall;rename d into x,Run into Call.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
intros owns Rx;exact(proj1(YbA2 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call owns(Ya1 x y bs tx msg fence first eq_refl owns Rx))). }
split;[apply(Yh2 z);[exact J|exact(f_equal(@Yx _)End)|exact(f_equal(@memaddrs 64 _)End)|exact(f_equal(@be 64 _)End)]|].
split;[unfold Ya;rewrite Locals;exact Ad|].
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- split;[intros own Ia;exact Ia|]. exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(Pass & J & Au & Msg & High).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Pu:Yj u ev 112=panSem.Word pm).
{ unfold Yj;rewrite High,Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:Yj u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold Yj;rewrite Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Fit & Cap & _).
change(w2n hp<=scratchStart)in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n Yy)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,Yq in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qnf.lreach_dec in Later;destruct Later as[[-> _]|(orig & LoadOrig & Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _(pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(YeC u ev 112 pm Eu(Yca u ev 112 Mu Fr ltac:(lia)eq_refl)Pu)as Get.
change(eval u(Op asm.Add[Yf3 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists(set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(Yh2 u);[exact J|reflexivity|reflexivity|reflexivity]|]].
pose proof(YgF o u bs tx msg fence first key
(YeA o h u bs tx msg fence first(Ya1 o h bs tx msg fence first Eq)
(YeA h d u bs tx msg fence first Paid Pass))Key)as Ku.
refine(conj _(conj _(conj(YgF u(set_var(strlit "originator")(ValWord key)u)bs tx msg fence first key(Ya1 u(set_var(strlit "originator")(ValWord key)u)bs tx msg fence first eq_refl)Ku) (conj _ Alive)))).
3:{ unfold YamF in Path.
lazymatch type of Path with reached _ _(Seq ?q(Dec ?name ?sh ?e ?tl))_=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl))end. }
- exact(YaVQ u u(strlit "originator") (strlit "beneficiary") (ValWord key)_ ltac:(discriminate)Au).
- exact(Ybsi u u _ _).
Qed.
Theorem YeWM input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lreach opcode h site x ->YJ site f args ->List.In f(List.tl(List.tl YLi)) ->lower<=clock x ->
exists z key,mapped z /\YdG z bs pl rows n bo arr tx log builder msg fence first /\
Ya z(strlit "beneficiary")(ev+n2w 240)%w /\Ya z(strlit "originator")key /\
Ycv bs tx msg fence first z key /\reached opcode h Y08 z /\lreach Y08 z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(Ykvn h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
M Eq B Loc Floor At Here(or_intror In))as(y & key & My & I & Addr & Orig & Key & Path & Next).
unfold destruct_alive in Next,Path.
apply Yhi in Next;destruct Next as[[-> _]|(p & ls & rt & v & u & En & Call & Sh & Shape & Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in *.
assert(PathZ:reached opcode h Y08 z).
{ exact(reached_child _ _ _ _ _ _ Path(YwQ _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time(Y4b _ _ _ _(Yac _ _ _ _ Later)))).
pose proof(YeP _ _ _ _(strlit "is_account_alive")_ _ _ _ Path(conj eq_refl eq_refl)En)as Into.
pose proof En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yfpa input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Order Hi Fit eq_refl
(Yh2 y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
pose proof(Yh2 y c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:YdQ c bs tx(ev+n2w 240)%w)by(left;exact(conj Hi Fit)).
destruct(YfL c bs tx _(proj2(proj2 Ic))Mode)as(Tk & Bl).
assert(Pass:Yb1 y z bs tx msg fence first).
{ apply(YeA y u z bs tx msg fence first);[|exact(Ya1 u z bs tx msg fence first eq_refl)]. intros owns Ry.
exact(proj1(Ybnq input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tk Bl eq_refl(proj1 Ic)owns(Ya1 y c bs tx msg fence first eq_refl owns Ry))). }
pose proof(YgF y z bs tx msg fence first key Pass Key)as Kz.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(Yh2 u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _(conj _(conj Kz(conj PathZ Later))))).
- exact(YaVQ y u(strlit "alive") (strlit "beneficiary")v _ ltac:(discriminate)Addr).
- exact(YaVQ y u(strlit "alive") (strlit "originator")v _ ltac:(discriminate)Orig).
Qed.
End QE0.

Module QbDg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDM QaW0 QbzF QaXW QciN QaLQ Qpx QbTc QctN QciZ Q4v QeD Qbcd Qcj QY QT Qb8 QaK Qap Qbg QaE Qgx QCD Q4k QaM QQ QjR Qbp Qab Qkv QoB QJ Qac Qag QkZ QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition YaxK bs tx msg fence first(s:S):Prop:=
Yek bs tx msg fence first s /\
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\Yaw s ev rec.

Lemma YcxH bs tx msg fence first(s t:S):
Yx s=Yx t ->memaddrs t=memaddrs s ->be t=be s ->
YaxK bs tx msg fence first s ->YaxK bs tx msg fence first t.
Proof.
intros Eq D B(Old & e & r & Fr & Gap & Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
assert(Keep:forall p,Ycx bs tx msg fence first s p ->Ycx bs tx msg fence first t p).
{ intros p(pm & addr & H & A & Key & L).
exists pm,addr;unfold Yj;rewrite Mem;refine(conj H(conj A(conj _ L))).
refine(Yk7 bs tx msg fence first s t addr _ Key).
intros owns O;exists owns;split;[exact(YSi s t _ _ _ _ _ _ O(eq_sym Eq)D B)|auto]. }
destruct Old as(Loc & Marks & Saved & Links).
refine(conj _(conj(Y3O s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+ intros ev A;unfold YD in A;rewrite Gl in A.
exact(Keep ev(Loc ev A)).
+ intros rec p(ev & top & tail & (A & C & Ch) & Edge).
rewrite Gl in A,C.
pose proof(Yim t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L & Out & Res) & Target).
split;[|exact(Keep p Target)].
split;[exact(Ym7 s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yj;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above & owns & Rt & O).
exact(conj Above(ex_intro _ owns(conj(YSi s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+ intros ev top tail(A & C & Ch);rewrite Gl in A,C.
unfold creation_pairs,Yj;rewrite Mem.
exact(Links ev top tail(conj A(conj C(Yim t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(Yei s t e r(eq_sym Eq)Stack))).
Qed.

 
Definition Ykv2 bs tx msg fence first(h y:S)op:Prop:=
let body:=Yh(Yaz op)in
exists pre en mid flag,evaluate(YdN body,h)=(None,pre) /\
Yx pre=Yx en /\reached body h Ybm en /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\
(forall ev,YG ev ->YD h ev ->exists pm,Yj h ev 112=panSem.Word pm /\YbwL en ev pm) /\
YlW en /\
(~YaxK bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\Yl y=Yl mid /\YaxK bs tx msg fence first en /\
~Yek bs tx msg fence first mid)).

Lemma Ykv3(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) ->
Yl y=Yl t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~Yek bs tx msg fence first y ->Ykv2 bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YdmJ op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(YaxK bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YcxH bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(YmY bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(YaoH en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YeYp ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))
as((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(YgNv start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition Ykv5 bs tx msg fence first(h t:S)op exn:Prop:=
let body:=Yh(Yaz op)in
let err:=Some(Exception(strlit "EvmErr")exn)in
(evaluate(YdN body,h)=(err,t) /\~YaxK bs tx msg fence first t) \/
exists pre en mid,evaluate(YdN body,h)=(None,pre) /\
Yx pre=Yx en /\reached body h Ybm en /\
YlW en /\evaluate(Ybm,en)=(err,mid) /\
Yl t=Yl mid /\~YaxK bs tx msg fence first pre.

Lemma Ykv6(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached(Yh(Yaz op))h Ybm en ->Y7 en) ->
Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl y=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~Yek bs tx msg fence first y ->Ykv5 bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YP _ _ _ _ Run M)as Mt.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(Yacn op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].
- left;split;[exact Early|].
intros(Old & _);apply Bad.
exact(YgMY start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YcxH bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(Yc4Y ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YIL ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YaMQ start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & r & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold YD in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.
apply Bad;exact(Yc37 start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C(YvY ev rec _ _ _ W(YvY ev rec _ _ _ Wt Wy))Old).
Qed.
End QbDg.

Module Qdu0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qma QaVm QIQ QaG0 QaVl QE0 Qa4n Q5W QhR QaYT Qpx QbTc Q4v QbDg QcaK QeD QKJ QcHC Qc0k QaIQ Qas QY QT Qb8 QZ Qa1 Qap Qbg Qcc QaE Qgx QNK Qbr QQ Qbp Qgf Qab Qkv QJ Qac Qag QkZ Qaa QN QG Qj3 Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ykv4(pre en t:S)ev rec tail pm bs tx msg fence first:
Yx pre=Yx en ->YaK pre ev rec tail ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first pre ev ->
Yj en ev 112=panSem.Word pm ->YbwL en ev pm ->
YaS3 en t ev rec tail ->Y8o en ev ->
YmC pre t bs tx msg fence first ->Yb7X pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap(p & addr & Ptr & Field & Key & _)Pm Quiet
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits(Pres & Msg & Marks).
unfold Yj in Ptr,Field;rewrite(f_equal fst Data:memory pre=memory en)in Ptr,Field.
unfold Yj in Pm;rewrite Pm in Ptr;injection Ptr as <-.
destruct Quiet as(sender & to & From & To & Where).
pose proof(proj2(Args sender to From To))as Dest.
assert(Safe:Ycv bs tx msg fence first t to).
{ destruct Where as[->|Same].
- left;right;destruct Fr as(Floor & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
- unfold Yj in Same;rewrite Field in Same;injection Same as <-.
exact(YgF pre t bs tx msg fence first addr Pres Key). }
assert(Place:w2n child+280<=w2n(cm+n2w 32)%w).
{ destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YzL,YoX,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.

Lemma Ykv1 input ctxt s0 k(start origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YU s ->
mapped s ->Yln origin ->Yl s=Yl origin ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
Yee y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall en,reached YU s Ybm en ->Y7 en) ->
YgNh bs pl rows n bo arr tx log buf address msg fence first lo s ->
let Live:=Yek bs tx msg fence first in
~Live y ->Yxq s y(fun _ h t _=>Live h /\~Live t) ->
Yxq s y(fun op h t _=>(op=240 \/op=245 \/op=241 \/op=242) /\Live h /\~Live t).
Proof.
intros Decl Iter M Meter Tick SepHead Post Arenas Setup Live Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj _(conj Old Bad)).
enough(NotQuiet:~(w2n b=244 \/w2n b=250))by(clear - Kind NotQuiet;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
assert(Ready:forall pre result,evaluate(YdN(Yh(Yaz(w2n b))),h)=(result,pre) ->
YaU result ->YaxK bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)
as(ev & rec & Fr & Sep & _ & Stack & _ & _ & _ & New & _).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct End as[(v & Ret & Fin)|(exn & z & u & Ret & Z & Err & Catch & Fin)].
2:{ destruct(Ykv6 start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op
(eq_trans Run(f_equal(fun a=>(a,t))Ret))
(fun en R=>Arenas en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))Z Err Catch Fin SepHead Damage)
as[(Early & Fail)|(pre & en & mid & Pre & _ & _ & _ & _ & _ & Fail)].
- exact(Fail(Ready _ _ Early eq_refl)).
- exact(Fail(Ready _ _ Pre Logic.I)). }
destruct(Ykv3 start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op
(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin SepHead Damage)
as(pre & en & mid & flag & Pre & Data & R & Call & Recipient & Args & Loss).
destruct Loss as[Fail|(-> & Eq & Good & Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)
as(ev & rec & Fr & Sep & Stack0 & Stack & Slot & _ & _ & Prior & Log & (tail & root & stack & Chain & Nest & (hp & Hp & Tx & Msg & Hi & IxPre & OrderPre & Marks) & Start & Room) & Recover).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R))as Here.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(YaYF en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)
Fr Sep St L Args Call)as Push.
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(YaTW en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here)
(Arenas en Here)Fr Sep St L Push)as Entry.
assert(Ev:YD h ev).
{ change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm & Ptr & To).
assert(Pm:Yj en ev 112=panSem.Word pm).
{ unfold Yj in Slot,Ptr |- *;rewrite <-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YpZ origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
assert(BadHeap:~YmC pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(Ykv4 pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep
(proj1 Prior ev(proj1(proj1 Stack)))Pm To Active Fits Heap). }
destruct(evaluate_invariants _ _ _ _ Pre)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(D1 & _ & B1 & _).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbg.reached_byte_order _ _ _ _ R). }
refine(YhaC input ctxt s0 k(w2n b)h en mid bs Decl
(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path))Op R _).
exact(YfBu pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks
(YJR y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
Qed.
End Qdu0.

Module QcHK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qa4n QXH Qug QiF Qpx QciZ Q4v Qdu0 QcaK Qa8r Qvg QdA Qas QT Qan Qa1 Qbj Qaj QNK Qc6 QaD Qpb QbE Qa5 QQ QaQ Qcy Qbp Qab Qai QfO QJ Qaa QN QG Qaz Qeu Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YdPw(bs tx msg fence first:word 64)op(h t:S) (_:option(result 64)):Prop:=
(op=240 \/op=245 \/op=241 \/op=242) /\
Yek bs tx msg fence first h /\~Yek bs tx msg fence first t.

Theorem Ykvz input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb(x y:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
(forall en,reached QG.entry_call start Ycc en ->cut<=clock en ->Y7 en) ->
Yq7 head cut ->
(forall z,QbE.driver_prefix head z ->cut<clock z ->
YbT z tx /\
log_ready z bs tx msg fence first /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
let H:=fun z=>Yfk start bs pl rows n bo arr tx log buf address msg fence first lo z /\
YbL start z /\Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)in
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->
H x ->H y ->Yek bs tx msg fence first(dec_clock x) ->~Yek bs tx msg fence first y ->
YSr(dec_clock x)y ->
Yxq(dec_clock x)y(YdPw bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less
(Sep & Bank & J)Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields & Logs & Layout).
pose proof(Yn _ _ _ _ _ _ Route(Ycf head x Path))as Loop.
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(Yn _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(Yktp bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After
(Arena x(Yn _ _ _ _ _ _ Sys Loop)ltac:(lia))Layout Sep Bank J Fields Old Logs)as Setup.
refine(Ykv1 input ctxt s0 k start x(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo
D Root Mx(Credit x Path On ltac:(lia))eq_refl(proj1 Post)
(YJR(dec_clock y)y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2(proj2 Post))))
_ Setup Bad(Ykvw start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo
Mx Launch(proj1 Post)Old Bad)).
intros en R.
pose proof(Yn _ _ _ _ _ _ Iter R)as At.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys At)_).
exact(N.le_trans _ _ _ Time(YwH _ _ _ _ At)).
Qed.
End QcHK.

Module QayA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhC Q8v Qaw8 QeD Qr1 QY QU Qbp QJ Qag QmP QN QdY Qj3 Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition Yzd(s:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
Ybu s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Ya s(strlit "caller")sender /\Ya s(strlit "to")recipient /\
Ycv bs tx anchor fence first s sender /\Ycv bs tx anchor fence first s recipient.

Lemma Y1b body target(h pre u en:S):
evaluate(body,h)=(None,pre) ->reached target h Ybm en ->
Yx pre=Yx u ->Yx en=Yx pre ->
YDt u en ->YeWP pre u ->Yzd en.
Proof.
intros Prefix Reach Data Same(sender & recipient & From & To & LocalTo & Case)
(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & Tables & Log & ToOk & pm & Pm & FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D & _ & B & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
assert(Pass:forall addr,Ycv bs tx anchor fence first pre addr ->Ycv bs tx anchor fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx anchor fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx anchor fence first owns R _ _ _ _).
- rewrite D;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+ rewrite D;exact(YbN _ _ _ _ Reach).
+ rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _(Pass recipient(ToOk recipient LocalTo)))))).
apply Pass;destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold Yj;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End QayA.

Module QcHL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbpD QbzF Qa4n QaXW Qpx QcHA QcHK QciZ Q4v QbDg Qxq QT Qb8 QaK Qa1 Qbg Qbu QaE Qgx QLv QFp QQu QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(Yek bs tx msg fence first).

Lemma YgNt(u last z v:S)ev rec ex:
mapped last ->Yaw u ev rec ->Yvh ev rec u last ->
Yl z=Yl last ->FLOOKUP(locals z)(strlit "err")=Some ex ->
evaluate(Yve,z)=(None,v) ->Yl y=Yl v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YaMQ start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Catch End Post)as(e & r & E & R & B).
pose proof(proj1(proj1(proj1 A)))as(Ev & Cur & _).
unfold YD in E;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
exact(Yc37 start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YvY ev rec u last y A B)).
Qed.

End PaidExit.

Import ListNotations.


Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(Yek bs tx msg fence first).
Local Abbreviation Ready:=(YaxK bs tx msg fence first).

Definition YgNr(f:decl 64) (h t:S) (r:option(result 64)):Prop:=
let body:=Yh f in let prefix:=before_mark YbU body in
(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path YbU target u body h /\
Yx pre=Yx u /\Ready u /\YbLF f h u t ev r)).

Lemma YkvO(start h t y:S)f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(Yh f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(Yve,z)=(None,v) /\Yl y=Yl v)) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(Yh f)h Ybm en ->Y7 en) ->
~L t ->~L y ->YgNr f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(Yard h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Exec & Data & Path & At & Bind & Exit & _)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YcxH bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~Yvh ev rec u last).
{ intro W;apply Bad.
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- exact(Yc37 start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(YvY ev rec u last y W(YIL ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(YgNt start y bs pl rows n bo arr tx log buf address msg fence first lo Post
u last z v ev rec ex(YP _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(YbLF f h u last ev r)as(en & mid & val & Eq & Reach & A & G & Gen & E & Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No YAF Yum r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No Yyd cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.


Definition YgNs bs tx msg fence first op h t r:=
YdPw bs tx msg fence first op h t r /\
((op=241 \/op=242) ->YgNr bs tx msg fence first(Yaz op)h t r).

Lemma YkvR(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU s Ybm en ->Y7 en) ->
~Yek bs tx msg fence first y ->
Yxq s y(YdPw bs tx msg fence first) ->
Yxq s y(YgNs bs tx msg fence first).
Proof.
intros M Post Arena Bad(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Gap & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(Yn _ _ _ _ _ _ Site Path)as At.
refine(YkvO bs tx msg fence first start h t y(Yaz(w2n b))r pl rows n bo arr log buf address lo
_(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(Yn _ _ _ _ _ _ At R))
(proj2(proj2 Gap))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End QcHL.

Module QakG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaG0 QaVl QhC QRE Q5W QVc QaYT QayA QeD QAs QbjP QaIQ QaMZ QY QT Qdd Qa2 Qb8 Qj7 QcK QcW QZ QbF Qap Qko Qbg Qcc QaE QaL Qvz QsY QQ QbS QiP QgB QyW QoL Qab Qkv QJ Qac Qag Qov QiX Qj4 QN QdY Qbh QxG Qj3 QIK Qad Qbo Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YbwZ(en:S)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender /\Yj en msg 32=panSem.Word recipient /\
Ycv bs tx anchor fence first en sender /\Ycv bs tx anchor fence first en recipient.

Lemma Ybhn(s en site:S)msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj en msg off=Yj site msg off) ->
transfer_arguments s site msg -> ~YbwZ en msg ->~Yzd s.
Proof.
intros Frame J Cells Args Miss(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(R & Ix & Fld & Links) & Log & From & To & A & B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(YrL s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send & Recv).
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb2 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxg s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient B))))).
Qed.

Definition YxK(entry:S) (child cr msg:word 64):Prop:=
YbwZ entry msg /\YdS(w2n cr)(globals entry) /\
YgE entry child(cr+n2w 103)%w.

Definition YcxD(s t:S)ev rec tail root stack:Prop:=
exists entry final child cr msg out,
reached Ybm s(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final /\
YD entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
Yj entry child 112=panSem.Word msg /\YxK entry child cr msg /\
transfer_arguments s entry msg /\
Yj entry msg 152=Yj s ev 168 /\Yj entry msg 160=Yj s ev 176 /\
memory entry cr=panSem.Word ev /\Yj entry cr 8=panSem.Word rec /\
Yj entry cr 16=panSem.Word(n2w 1) /\
YaK entry child cr((ev,rec)::tail) /\
nested_frames root(cr::stack)((child,cr)::(ev,rec)::tail) /\
YzL s entry ev rec /\
(Y8o s ev ->holds(suspended_output ev cr)(memory entry)) /\
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Theorem Yku7(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->YbKd false s t ev rec ->
Yzd s ->
YcxD s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len)Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Marks j J);unfold Yj;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite(Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:YzL s entry ev rec).
{ refine(YbaM s site entry ev rec Up _).
apply(Yb3L site entry ev rec rec Fr0 Gap0(N.le_refl _) (YQE _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+ refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec(n2w 1)_ _ _ _(Y4I s entry ev rec tail root stack Chain Nest Guard)).
* discriminate.
* refine(conj Par(conj _(conj _(Ybo entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+ split;[apply allocated_child;assumption ||lia|].
split;[exact Guard|].
split.
* refine(YgwK s site ready entry ev cr sp Fr0 ltac:(lia)Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
* exact(conj Registered OlderEntry).
Qed.

Lemma Ybw2(pre en mid:S)ev rec tail root stack:
mapped en ->Y7 en ->Yx en=Yx pre ->
YG ev ->w2n rec+104<=w2n ev ->Yaw pre ev rec ->
YaK pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yn5 pre ev rec ->Yzd en ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YcxD en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yei pre en ev rec Data Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(Yku7 en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(Yb7K false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End QakG.

Module Qax5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaVm QS8 QE0 Q5W QblG QakG QeD QaMZ QY QT Qah Qdd Qcr Qeq Qc5 QpG Qia Qj7 QZ Qap QaE Qaj QaL QaNn QbK QaV QQ QbZ Qo6 QOR Qab Qai QhN QaVe QkG QdW QC6 Qaf QJ QaW Qac Qag Qaa QN QdY QG Qbrn QlK QmS Qjp Qj3 Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YYs input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->YxK entry child cr msg ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall a,w2n cr<=w2n a ->Yw2 en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows & Order & _)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaN _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(Cut:lower<=clock last)by lia.
assert(Ev1:YD en child)by(change(YD(Yl en)child);now rewrite F).
assert(Ptr1:Yj en child 112=Word msg)by(change(Yj(Yl en)child 112=panSem.Word msg);now rewrite F).
assert(Ord:YdS(w2n a)(globals en)).
{ rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
Tables & Journal & From & To & A & B).
pose proof(Yeb entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)F)
(f_equal memaddrs F)(f_equal be F)Tables)as Live.
assert(Lift:forall key,Ycv bs tx anchor fence first entry key ->Ycv bs tx anchor fence first en key).
{ intro key;apply YgF;intros X;apply YgR;exact F. }
rewrite <-(f_equal globals F:globals en=globals entry)in Journal.
unfold Yj in From,To;rewrite <-(f_equal memory F:memory en=memory entry)in From,To.
assert(Above:scratchStart<=w2n a)by lia.
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(Yajf input ctxt s0 k lower en r last child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Body Cut Ev1 Fr Ptr1 Live Journal
From To
(Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_ & _ & Keep).
refine(Keep a Above _).
intros w y rv Hit Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _(YN _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(Yn _ _ _ _ _ _ Move Hit)as Read.
exact(Yahv input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Pro Read Above Ord Exit).
Qed.
Lemma YaJL input ctxt s0 k lower(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YxK s child cr msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMr child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
Yaop child a ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YN _ _(proj1 M)_ _ Rp).
assert(Even:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(YgE(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(YYs input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yb1j input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(YZQ a Above)Eval Good). }
assert(Watch:forall a,YMr child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia. }
refine(YYN s t child cr a out M Em Ev Cur Fr Gap _
(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Y8i child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YSA;[exact(Y8i child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Ybzw s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(YYN s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(YYN s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.

Theorem YeWS input ctxt s0 k lower(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached QG.entry_call(set_clock k s0)Ybm s ->
YG ev ->w2n rec+104<=w2n ev ->Yn5 s ev rec ->
YcxD s t ev rec tail root stack ->YaS3 s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(YaJL input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E & C & Keep & Extra & Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YMr child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Yo4 entry t child cr _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))Same).
- split.
+ refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ split.
* refine(YbaM s entry t ev rec Up _).
apply(Yb3L entry t ev rec rec Fr0 Sep(N.le_refl _) (YQE _ _ _ _ Up Log)).
intros a H _;apply High;lia.
* split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i & I & ->)|(i & I & ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+ apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qax5.

Module QblJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ Q8v Qbrz QWp QarQ QciQ QSD Qaw8 QeD Qa9H Qb3A Qbua QR9 QUK Qvg Qadi Qas Qxq QY QT QU Qkb Qan Qap QaE Qgx Qaj QaD Qkl QQ Qa6 QOR Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Lemma YbwX op(h x:S)ev site args p ls rt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->YaQJ h x ev bs tx msg fence first ->
exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr.
Proof.
intros Op M Fr Ev At Site Here(vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key).
pose proof(binding_spine_path sender_site Yalh sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YdV5 h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site(Yey op)=Some args).
{ rewrite(Ycgy _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YRW]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.


Theorem YaQK input ctxt s0 k sys lower kb(h:S)op ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh(Yaz op))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
Ycu1 s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev ->
YePf s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Bad & Site & Lost).
destruct Names as[->| ->].
- exfalso.
destruct(YbwX op h x ev site args p ls rt Op Mh Fr Ev At(Site eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & [K|(Al & _ & owns & R & Own)]).
{ exact(Bad eq_refl(ex_intro _ target(conj Addr K))). }
apply Lost.
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
exact(proj1(proj2(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter).
Qed.
End Loss.
End QblJ.

Module QbOP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 QWp QarQ QSD Qaw8 QblJ QeD QKJ Qa9H QR9 QUK Qvg Qas Qxq QY QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Ybw1 input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Ydxy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(Yc04 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Yfpf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbOP.

Module Qci0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QyJ QaeS QcHv QcHx Qaf6 QcHw QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QbOP QeD QKJ Q8M QPW QbKb QR9 QaAU QaZ6 QUK QWK Qvg Qci Qas Qxq Qkg QY QT Qkb QXl QGP Qb8 Qan QZ Qap QbV Qbg Qbu QaE Qgx QbQ Qaj QaD QaV Qbr QpV QdN Qkl QQ QjR Qa6 QeV Qab QaMl Qai Qao QJ Qbv Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YdPG input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->(Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec) /\YdWc op h ev /\
(forall z,evaluate(before_mark Yqw(Yh f0),h)=(None,z) ->
YD z ev /\Yj z ev 32=Yj h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YcnP input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark YbU(Yh f0))h site x ->
Live ev rec a x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->
Live ev rec a z /\record_words x z rec /\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32)as(J0 & J1 & J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|exact(conj(YPK x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words x y rec /\Yj y ev 32=Yj x ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yj;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
* intros u y Fresh(Lu & Ru & Len);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(YpK x u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0 & Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz & W & _).
exact(conj Lz(YpK s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Yqw(before_mark YbU(Yh f0))=
before_mark Yqw(Yh f0))by(apply YePy;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite <-Cut in Exec.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(YePu s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h z f0 None Kind Mh _
(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz & Len).
- intros site f args Name Here x p ls rt v y At(I0 & Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymf in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne & Ng & F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly & _ & L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfW _ _ _ _ _ Path)as(y & Exec & Eq).
destruct(YePp s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 None sender_site
Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy & _).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YP _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End Qci0.

Module Qc0x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qkh QaG0 QcaC Quj Qug Q5W QbwM Qpx Qbrz QbGO QWp QarQ QSD QbpC Qaw8 Q4v Qci0 QblJ QcaK QaIP Q8N QbKb Qvg Q8y QaMZ Quw QdA Qas Qxq QY QT Qb8 Qan QaK Qa1 Qap Qcc Qbu QaE Qgx QbQ Qaj QuH QaD Qpb Qbr Qkl QaM QQ QbS Qab Qai QJ Qac Qaa QN QdY QG Qaz Qad Qeu Qaw.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YeWT(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(before_mark YbU(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
Yek bs tx msg fence first pre /\
(YaQJ h pre ev bs tx msg fence first /\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path YbU target u(Yh(Yaz op))h ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
Ya67 u ev) /\
(forall t,Yb7X pre t bs tx msg fence first ->Yek bs tx msg fence first t).

Lemma Yktq input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
(forall h,Yl h=Yl x ->YdU h) ->YeWT(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs Range
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(YdPG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Y6n(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YXZ(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres). }
split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(YePA op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yab(Yl h)ev);rewrite H;exact Buf.
- change(Y7(Yl h));rewrite H;exact Arena.
- intros next;exact(YeE2 op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(YeWU(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qc0x.

Module Qdu1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaVm Qa4n Q5W QaYT Q8v QbGO QcHK Qaw8 QayA Q4v QcHL Qax5 QakG Qc0x QbDg QcaK Qas Qxq QY QT Qa1 Qcc Qbu QaE Qgx QaM QQ Qbp Qab Qai QJ QaW Qac Qag Qaa QN QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition YgMV bs tx msg fence first y op(h t:S)r:Prop:=
let body:=Yh(Yaz op)in
YdPw bs tx msg fence first op h t r /\
((op=241 \/op=242) ->
exists pre u target ev en mid value,
evaluate(before_mark YbU body,h)=(None,pre) /\
caller_path YbU target u body h /\Yx pre=Yx u /\
YaxK bs tx msg fence first u /\r=Some(panSem.Return value) /\
reached body h Ybm en /\YD en ev /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid /\Yl y=Yl mid /\
YDt u en /\(Ya67 u ev ->Y8o en ev) /\Yzd en /\
(exists rec tail root stack,YaK pre ev rec tail /\
YcxD en mid ev rec tail root stack /\YaS3 en mid ev rec tail) /\
~Yb7X pre mid bs tx msg fence first).

Lemma YkuU input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YU s ->
lower<=clock(snd(evaluate(YU,s))) ->
(forall en,reached YU s Ybm en ->Y7 en) ->
mapped s ->YeWT bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(YgNs bs tx msg fence first) ->
Yxq s y(YgMV bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex & Early & Bad)|(pre & Exec & Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)
as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Now & _);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(ev & rec & Fr & Sep & Old & Stack & _ & _ & _ & Now & (Input & T & J & _) & Log & (tail & root & stack & Chain & Nest & _) & _ & Recover).
destruct Cases as[NotReady|(u & target & e & Origin & Data & Ready & en & mid & value &
Ret & Reach & Act & Eq & Gen & Out & Addresses & Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yl y=Yl mid).
{ destruct End as[(v & _ & F)|(ex & z & v & Err & _)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq
(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(YWw h pre u ev(Yaz(w2n b))target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _(path_mapped _ _ _ _ M
(Yn _ _ _ _ _ _ Site Path))Fr _ Origin T J Input).
+ destruct Op as[->| ->];[now left|now right].
+ change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yx en=Yx pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YD en ev).
{ unfold YD;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YD in Act,A;rewrite A in Act;injection Act as <-.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(Ybw2 pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)
Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaN _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(YeWS input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)
Gen(Yn _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold Yn5,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj2(proj2 Rest)).
exact(YmY bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End Qdu1.

Module QR1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qma QaVm QIQ QE0 QbXO Qbt8 QRE QaYT Q8v QSD Qaw8 QcaK QeD QKJ Qb9 QaIQ QeH Qxq QY QT Qah QU QZ Qap Qcc QaE Qvz Qba QaM QQ QJ Qag Qov QmP QN QdY Qj3 Qad Qbo QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition YWx(pre en:S)bs tx msg fence first:Prop:=
exists sender recipient,Ya en(strlit "caller")sender /\Ya en(strlit "to")recipient /\
Ycv bs tx msg fence first pre sender /\Ycv bs tx msg fence first pre recipient.

Lemma YYh(h pre u en:S)ev f tgt bs tx anchor fence first:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YG ev ->YD h ev ->
caller_path YbU tgt u(Yh f)h ->Yx pre=Yx u ->
YDt u en ->YaQJ h pre ev bs tx anchor fence first ->
YWx pre en bs tx anchor fence first.
Proof.
intros Kind M Fr Ev Path Data(sender & recipient & From & Dest & LocalTo & Case)
(pm & addr & Ptr & Safe & Old & New & Key).
assert(A:Ydyg h u ev).
{ destruct Kind as[->| ->].
- exact(YbZL h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(YbZL h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p & to & P & Msg & To & Cases).
rewrite Ptr in P;injection P as <-.
assert(R:Ycv bs tx anchor fence first pre recipient).
{ unfold Ya in LocalTo,To;rewrite To in LocalTo;injection LocalTo as <-.
destruct Cases as[->|Field];[left;exact(Yeux ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as <-. }
exists sender,recipient;refine(conj From(conj Dest(conj _ R))).
destruct Case as[->|Field];[exact R|].
specialize(Field pm Msg);unfold Yj in New,Field;rewrite(f_equal fst Data:memory pre=memory u),Field in New.
now injection New as <-.
Qed.

Lemma Ybji(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YmC pre entry bs tx msg fence first /\
Ybu entry bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,Yj entry cm 16=panSem.Word sender /\Yj entry cm 32=panSem.Word recipient /\
Ycv bs tx msg fence first entry sender /\Ycv bs tx msg fence first entry recipient.
Proof.
intros M E D B Reach Keys Low Args
(sender & recipient & From & To & A & C)
(R & Ix & Fld & Links)J.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(YrL pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yiz pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[QaT.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ assert(Q:keeps_key(strlit "journal")Ydm Ybm=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+ destruct(Args sender recipient From To)as(Snd & Rec).
exists sender,recipient;refine(conj Snd(conj Rec _)).
assert(P:Yb1 pre entry bs tx msg fence first).
{ intros owns Rt;exact(Yiz pre entry _ _ _ _ _ _ Rt D B K L). }
exact(conj(YgF pre entry _ _ _ _ _ sender P A)(YgF pre entry _ _ _ _ _ recipient P C)).
Qed.

Lemma YkvV(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:
Yx pre=Yx en ->YaK pre ev rec tail ->
YjB bs pl rows n bo arr tx log buf msg fence first pre ->YWx pre en bs tx msg fence first ->
YaS3 en t ev rec tail ->Y8o en ev ->
YmC pre t bs tx msg fence first ->Yb7X pre t bs tx msg fence first.
Proof.
intros Data Chain Tables
(sender & recipient & From & To & _ & Key)
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits(Pres & Msg & Marks).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YzL,YoX,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj(YgF pre t bs tx msg fence first recipient Pres Key)(or_intror _)))).
rewrite Yq by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End QR1.

Module Qa62.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QS8 QE0 QRE QaPh QMx QaNs Qbcg QR1 Qax5 QakG Qb9 Qas QY QT Qj7 QZ Qap Qbg QaE Qaj QbK QaV QQ Qab Qai QdW Qao QJ QaW Qac Qag Qov Qaa QN QdY QG Qj3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YaYJ input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
Ready p /\
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ready t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybji pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(Yajf input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt & (Rt & Kt & Lt) & _).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
Lemma YkvN input ctxt s0 k lower(en t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YcxD en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
apply(YaPV pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(Yc1d pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Yc07 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move
(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End Qa62.

Module QcHM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qa4n QXH Qug QiF QhR Qpx QcHK Q4v Qdu1 QcHL Qa62 QR1 Qc0x Qa8r Qvg QdA Qas QT Qan Qa1 Qbj Qbg QaE Qgx Qaj Qc6 QaD Qpb QbE Qa5 QQ QaQ Qcy Qbp Qab Qai QfO QJ QaW Qac Qaa QN QG Qaz Qj3 Qeu Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yc33 bs tx msg fence first op(h t:S) (_:option(result 64)):Prop:=
(op=240 \/op=245) /\Yek bs tx msg fence first h /\~Yek bs tx msg fence first t.

Lemma YkvT input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YU s ->
lower<=clock(snd(evaluate(YU,s))) ->
YeWT bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(YgMV bs tx msg fence first y) ->
Yxq s y(Yc33 bs tx msg fence first).
Proof.
intros D start U P Iter Time Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre & u & target & ev & en & mid & value & Exec & Origin & Data & Ready &
Ret & Reach & Act & Eq & Gen & Out & Y & Addresses & Output & Rows & Switch & Bad).
destruct Switch as(rec & tail & root & stack & Chain & Entry & Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(e & c & Fr & _ & Old & Stack & _ & _ & _ & _ & (Input & Indexed & Journal & Low) & _ &
(l & a & j & _ & _ & hp & _ & _ & _ & _ & Tables) & Bound & _).
assert(Same:e=ev).
{ assert(A:YD pre e)by exact(proj1(proj1 Stack)).
unfold YD in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
assert(Keys:YWx pre en bs tx msg fence first).
{ refine(YYh h pre u en ev(Yaz(w2n b))target _ _ _ _ _
_(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path)))
Fr _ Origin Data Addresses Input).
- destruct Op as[->| ->];[now left|now right].
- change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Old)). }
pose proof(proj2(YkvN pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P(Yn _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaN _ _ _ _ R))Low Indexed Journal
Keys Entry Dt Bt))as Heap.
apply Bad.
exact(YkvV pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first
(eq_trans Data(eq_sym Eq))Chain Tables Keys Active(Output(Bound target u t value Origin Run))Heap).
Qed.
Theorem YkvU input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb(x y:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
(forall en,reached QG.entry_call start Ycc en ->cut<=clock en ->Y7 en) ->
Yq7 head cut ->
(forall z,QbE.driver_prefix head z ->cut<clock z ->
YbT z tx /\
log_ready z bs tx msg fence first /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
let H:=fun z=>Yfk start bs pl rows n bo arr tx log buf address msg fence first lo z /\
YbL start z /\Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)in
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->
H x ->H y ->Yek bs tx msg fence first(dec_clock x) ->~Yek bs tx msg fence first y ->
YSr(dec_clock x)y ->
Yxq(dec_clock x)y(Yc33 bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less
(Sep & Bank & J)Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields & Logs & Layout).
pose proof(Yn _ _ _ _ _ _ Route(Ycf head x Path))as Loop.
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(Yn _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(Yktq bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After
(Arena x(Yn _ _ _ _ _ _ Sys Loop)ltac:(lia))Layout Sep Bank J Fields Old Logs
(fun h Eq=>proj1(YpZ x h(Credit x Path On ltac:(lia))Eq)))as Setup.
assert(Bound:lower<=clock(snd(evaluate(YU,dec_clock x))))by exact(N.le_trans _ _ _ Time(YaN _ _ _ _ Iter)).
assert(Arenas:forall en,reached YU(dec_clock x)Ybm en ->Y7 en).
{ intros en R.
pose proof(Yn _ _ _ _ _ _ Iter R)as At.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys At)_).
exact(N.le_trans _ _ _ Time(YwH _ _ _ _ At)). }
refine(YkvT input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Setup _).
refine(YkuU input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Arenas Mx Setup _).
refine(YkvR start _ _ bs pl rows n bo arr tx log buf address msg fence first lo Mx(proj1 Post)Arenas Bad _).
exact(Ykvz input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y
D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less(conj Sep(conj Bank J))Post Old Bad Launch).
Qed.
End QcHM.

Module QaE6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZi QaJh QLy Q0F QaPZ QaPg Qam0 Qa4n Qa9J Q4v QcHM QeD QVK QY Q44 QT QU Qke QWA Qarq QaK QZ Qa1 QbF Qap Qca Qak QaE Qay3 QUu QaM QQ QeV Qbp Qab QJ Qac Qag QN QbWQ Qam Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Definition YgM3 bs tx msg fence first op(h t:S)r:Prop:=
Yek bs tx msg fence first h /\~Yek bs tx msg fence first t /\
((op=240 /\creation_trace h t false r) \/ (op=245 /\creation_trace h t true r)).

Lemma Yku9(s y:S)bs tx msg fence first:
mapped s ->Yxq s y(Yc33 bs tx msg fence first) ->
Yxq s y(YgM3 bs tx msg fence first).
Proof.
intros M(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Op & Good & Bad) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YO0 h t false r Mh Flow Run)).
- right;exact(conj Op(YO0 h t true r Mh Flow Run)).
Qed.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition Yc32(s h t:S)second r:Prop:=
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby(set_locals ls(dec_clock u)) /\
YZf u(set_locals ls(dec_clock u))mid t r /\
YasR bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.

Definition YgMZ(s:S)op(h t:S)r:Prop:=
Yek bs tx msg fence first h /\~Yek bs tx msg fence first t /\
((op=240 /\Yc32 s h t false r) \/ (op=245 /\Yc32 s h t true r)).

Lemma Ykto(s y:S):
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq s y(YgM3 bs tx msg fence first) ->
Yxq s y(YgMZ s).
Proof.
intros Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
creation_trace h t second r ->Yc32 s h t second r).
{ intros second Hit[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Origin & Enter & Root & Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Ok & _).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
Lemma YasS(en x:S)ev bs tx msg fence first:
code en=Yi ->YG ev ->YD en ev ->Ybd en ->
Ycx bs tx msg fence first en ev ->w2n msg+176<=scratchStart ->
caller_path account_mark sender_site x Yby en ->
YHA en x ev /\exists addr,Ya x(strlit "sender_address")addr /\(Ycv bs tx msg fence first en addr /\exists pm,Yj en ev 112=panSem.Word pm /\Yj en pm 32=panSem.Word addr).
Proof.
intros C Fr Ev(w & Empty) (pm & addr & Ptr & Field & Key & Loc)Bound Path.
rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(YcTL _ _ _ _ _ Guard)as ->.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(YS3 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(YS3 _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(YS3 _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(YekW(set_var(strlit "empty")empty(set_var(strlit "call_data")cd en))y ev w C Ev Empty Clear)as(G & W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:YD y ev)by(unfold YD;rewrite G;exact Ev).
assert(P:Yj y ev 112=panSem.Word pm).
{ unfold Yj;rewrite W;[exact Ptr|].
intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:Yj y pm 32=panSem.Word addr).
{ unfold Yj;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal(@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite(Yq ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qay3.loaded_word y _ _ pm m(Ydy y _ _ 112 Ey)P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:Ya z(strlit "msg")pm)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qay3.loaded_word z _ _ addr v(Ybc z _ _(n2w 32)M)A ReadAddr)as ->.
exists addr;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Key(ex_intro _ pm(conj Ptr Field)))].
Qed.
Definition Ybjj(en mid:S)ev bs tx msg fence first r:Prop:=
exists x ls rt z val last addr,
caller_path account_mark sender_site x Yby en /\reached Yby en sender_site x /\YHA en x ev /\
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt /\
reached Yby en(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\(Ycv bs tx msg fence first en addr /\exists pm,Yj en ev 112=panSem.Word pm /\Yj en pm 32=panSem.Word addr) /\
evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl mid=Yl last.

Lemma YaDv(en mid:S)ev msg bs tx fence first r:
mapped en ->YG ev ->YD en ev ->Ybd en ->
Ycx bs tx msg fence first en ev ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
Ye6g en mid r ->Ybjj en mid ev bs tx msg fence first r.
Proof.
intros M Fr Ev Emp Target Bound Flow(x & y & Path & Site & Bind & Exit).
destruct(YasS en x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target Bound Path)as(Clear & addr & A & Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,QJ.entry_call x(strlit "get_account")sender_args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _(conj _(conj Key(conj Run(conj _(conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(b,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Definition YaxL(s h t:S)second r:Prop:=
exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,YD pre ev ->Ybjj en mid ev bs tx msg fence first o).

Lemma YgNx(s h t:S)second r:
mapped h ->~Launch t ->
Yc32 bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YaxL s h t second r.
Proof.
intros M Bad(pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;apply Bad;exact(YmY _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Definition YgNy(s:S)op(h t:S)r:Prop:=
Launch h /\~Launch t /\
((op=240 /\YaxL s h t false r) \/ (op=245 /\YaxL s h t true r)).

Lemma Yktr(s y:S):
mapped s ->Yxq s y(YgMZ bs pl rows n bo arr tx log buf address msg fence first lo s) ->
Yxq s y(YgNy s).
Proof.
intros M(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op & Trace)|(Op & Trace)].
- left;exact(conj Op(YgNx s h t false r Mh Bad Trace)).
- right;exact(conj Op(YgNx s h t true r Mh Bad Trace)).
Qed.
End Loss.
End QaE6.

Module Qdu2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QgW Qcj QT QU QsA Qan Qap Qaj QQ QKg Qab Qai QJ QfY Qac QtZ Qbs Qnu QazE QaG QN Qcsz Qar Ql2 QG QaO Qach.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem YkKo {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en(Ymp(Yh guestFn_get_account_optional))after ->
Yak mark bs pl rows n bo arr tx log builder msg fence first ->YeR mark tx 8 20 target ->
mapped mark ->Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YG child ->Ybf mark child msg ->YeH mark floor child a b ->w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
exists next,YeH result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(YaDQ mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 target(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Phase Key Mark)as(Ra & Next).
destruct(YDx mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(h & H & Al & Lim & Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(Ybl5 mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as RowA.
pose proof(YccT mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R(or_introl eq_refl)M Key Mark Fr Links)as LinkA.
pose proof(YaeJ mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Ywm)by(unfold Ywm;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- exists h;exact(Yh5 after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YaDQ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 target(or_introl eq_refl)ltac:(vm_compute;discriminate)M2 Rm(Ynf after m tx 8 20 target Fm Next)K2 Write)as(Rz & _).
pose proof(Ym7 after m _ _(f_equal(@memory _ _)Fm)LinkA)as Lm.
destruct(YDx m bs pl rows n bo arr tx log builder msg fence first child h a b Rm(Yh5 after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm & Hm & Am & Fitm & Rm').
pose proof(Ybl5 m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl)K2 Write)as RowZ.
pose proof(YccT m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm(or_introl eq_refl)M2 K2 Write Fr Lm)as Lz.
pose proof(YaeJ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
destruct(YgLM input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next & RowsT).
exists next;exact(Yh5 last result _ _ _ _ Final RowsT).
Qed.
End Qdu2.

Module Qdu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QaA QbL QaB Qdu2 QbOL QctP QVU Qcj QY QT QU Qauo Qau Qan QZ Qap Qaj Qaaf QtP QdN Qnq QyH QQ Qa6 Qgf Qc2 Qab Qai QbN QL2 QJ QaW Qac Qag QbA Qe4 Qgh Qnu Qaa QN Qaq QoD QG Qbo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem YkKw input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in
reached QG.entry_call start main sys ->reached main sys opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yee en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->YeR en tx 8 20 target ->YeR en bs 72 20 target ->
YG child ->YcZ en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\
YcZ t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix & Handles)Key Tk Bk Fr(_ & (floor & Rows) & Links)Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(YgTZ input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia)Ix Tk Bk Key Run)as It.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
pose proof(YaN _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_ & _ & Keep).
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory en)msg off).
{ intros off Fit;unfold Y8;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qaaf.ordered_message_handles;rewrite !W by lia;exact Handles]|].
pose proof Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Exec.
unfold opt in Exec;rewrite(proj1 installed_account_marks)in Exec.
destruct(YaB(YdR 8 "addr")_ _ _ _ eq_refl Exec)as(after & Mark & Tail).
assert(A:reached opt en(Ymp opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
split;[exact(proj1 It)|split].
- unfold Qaaf.ordered_message_handles in Handles.
apply(YkKo input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Tk Me Key Mark Sp Cap Fr Links Rows);try assumption.
+ rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+ rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(High:forall off,off<=176 ->Y8(memory t)child off=Y8(memory en)child off).
{ intros off Bound;unfold Y8;apply f_equal.
apply(Ya8v input ctxt s0 k en t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite Yq by lia;lia. }
unfold Ybf;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.



Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.


Theorem YkKv input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in
reached QG.entry_call start main sys ->reached main sys opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yee en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->YeR en tx 8 20 target ->YeR en bs 72 20 target ->
YG child ->YcZ en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\
YcZ t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Tk Bk Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yahb input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
unfold opt in Site,Run;rewrite Yvf in Site,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(YkKw input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K
(Ynf en e tx 8 20 target eq_refl Tk) (Ynf en e bs 72 20 target eq_refl Bk)Fr
(Yoe en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz & G & (floor & Rows) & L).
pose proof G as(hp & _ & _ & _ & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in *.
destruct(YaB empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:Yl t=Yl u)by exact(eq_trans Frame(Yjk _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next & H & _).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top & Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YbgZ z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq)
(f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->Yj t child off=Yj z child off).
{ intros off Dis;unfold Yj;apply HighK;destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ya5s z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L
(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt & Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End Qdu3.

Module Q9Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qi7 Qpa QT QU QTN QQ Qn5 Qai QJ QaS QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Definition Yaen {F}(x y:state 64 F):Prop:=
forall sp,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x /\
(forall low,YaG low(globals x) ->YaG low(globals y)).

Lemma YKg {F}(s t:state 64 F):YjD s t ->Yaen s t.
Proof. intros(H & Rest)sp _;split;[intros a A _;exact(H a A)|exact Rest]. Qed.

Lemma Ye6I {F}(s t u:state 64 F):
Yaen s t ->Yaen t u ->Yaen s u.
Proof.
intros P Q sp S;destruct(P sp S)as(H & K & D & L).
destruct(Q sp ltac:(rewrite K by(cbn;tauto);exact S))as(H' & K' & D' & L').
split;[intros a A B;rewrite(H' a A B);exact(H a A B)|].
split;[intros k I;rewrite(K' k I);exact(K k I)|].
split;[exact(eq_trans D' D)|intros low E;exact(L' low(L low E))].
Qed.

Theorem Yf3y input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->Ya s(strlit "addr")key ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaen s t.
Proof.
intros D start Site M R Phase Addr U P Run Time sp Sp.
split;[intros a A B;exact(Y1a input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log builder msg fence first D Site R key Phase Addr Sp B A U P Run Time)|].
split.
- intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
+ rewrite Sp;exact(YJO s t sp ret M Sp Run).
+ apply(Ysn s t _(proj1 M)Run);cbn in I;intuition congruence.
- split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(Yarg s t low ret(proj1 M)A Run).
Qed.
End Q9Y.

Module QaAp.
Import Base.
Import words.
Import panSem.
Import Qb9 QaR Qaq Qad Qqa.
Open Scope N_scope.

 
Definition YDA {F}(x y:state 64 F)bs tx msg fence first:Prop:=
forall owns,YZ x bs tx msg fence first owns ->
forall b len,owns b len ->w2n msg+176<=w2n b ->
forall a,YA b len a ->memory y a=memory x a.

Lemma Ya9s {F}(x y z:state 64 F)bs tx msg fence first:
Yb1 x y bs tx msg fence first ->
YDA x y bs tx msg fence first ->YDA y z bs tx msg fence first ->
YDA x z bs tx msg fence first.
Proof.
intros P A B owns R b len O L a W.
exact(eq_trans(B owns(P owns R)b len O L a W)(A owns R b len O L a W)).
Qed.

Lemma Yayt {F}(x y:state 64 F)bs tx msg fence first hp:
Yo x hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
YDA x y bs tx msg fence first.
Proof.
intros H K owns(h & os & fs & ws & P & _ & _ & B & T & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
b len O L a W.
destruct(Bounds b len O)as(_ & _ & Top).
rewrite(Yc7 x hp h H P)in Top.
unfold YA in W;apply K;lia.
Qed.
End QaAp.

Module QbrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QaA QbL QaB QGw Qb9 QbOL Qcau QctQ QVU Q9Y QaAp QY QT QU Qauo Qau Qan QZ Qap QTN Qaj QtP QdN Qnq QyH QQ Qa6 Qgf Qc2 Qv3 Qab Qai QbN QL2 QJ QaW Qac Qag Qe4 Qgh Qnu Qaa QaR QN Qaq QoD QG Qbo Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.


Theorem YaDJ input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in
reached QG.entry_call start main sys ->reached main sys opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yee en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->YeR en tx 8 20 target ->YeR en bs 72 20 target ->
YbT en tx ->
YG child ->YcZ en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\
(exists a b,YcZ t bs pl rows n bo arr tx log builder msg fence first child a b) /\
(forall i,i=152 \/i=160 ->Yj t msg i=Yj en msg i) /\
Yaen en t /\Yb1 en t bs tx msg fence first /\
Yfe en t tx msg /\YDA en t bs tx msg fence first.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key TK BK Fields Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yahb input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
pose proof Run as Whole.
unfold opt in Site,Run;rewrite Yvf in Site,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ynf en e tx 8 20 target eq_refl TK)as Tk.
pose proof(Ynf en e bs 72 20 target eq_refl BK)as Bk.
pose proof(Yn _ _ _ _ _ _ Sys Read)as AtOpt.
pose proof(YaN _ _ _ _ Read)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
pose proof(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ie.
pose proof(proj1(proj1 Ie))as Re.
destruct(YgT7 input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K
Tk Bk Fr
(Yoe en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz & ra & rb & G & (floor & Rows) & L).
pose proof G as(hp & _ & _ & _ & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in *.
destruct(YaB empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:Yl t=Yl u)by exact(eq_trans Frame(Yjk _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next & H & _).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top & Hframe);pose proof Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YbgZ z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq)
(f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|].
split.
{ exists ra,rb;split;[exact(proj1(proj1 It))|].
assert(Slots:forall off,off=168 \/off=176 ->Yj t child off=Yj z child off).
{ intros off Dis;unfold Yj;apply HighK;destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ya5s z t bs pl rows n bo arr tx log builder msg fence first child floor ra rb hp G Ptr Rows L
(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt & Lt).
split;[exists hp;exact Rt|exact Lt].
}
assert(Seen:forall own,YZ e bs tx msg fence first own ->
forall b len,own b len ->forall a,YA b len a ->w2n bs<=w2n a ->memory z a=memory e a).
{ intros own R b0 len Hold a C Fit.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr size=>base ptr size \/own ptr size).
pose proof(YhY e bs tx msg fence first base own Re R)as Tables.
destruct(resident_layout input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re O Tables
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity)ltac:(left;left;left;right;right;right;right;right;split;reflexivity))as(_ & _ & Frozen).
exact(Frozen a(conj Fit(ex_intro _ b0(ex_intro _ len(conj(or_intror Hold)C))))). }
assert(Msg:forall i,i+8<=176 ->Yj z msg i=Yj e msg i).
{ intros i Fit;unfold Yj;refine(Seen _ Re fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))_ _ _);
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Last:forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
{ intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(Older a A)). }
split.
{ intros i I;rewrite <-(Msg i ltac:(lia):Yj z msg i=Yj en msg i);unfold Yj;apply Last.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros p P0;split.
- intros a A B;rewrite HighK by exact A.
exact(Ya8v input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B A U P Get0 Low).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite P0;exact(YJO en t p rv Me P0 Whole).
* apply(Ysn en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(Yarg en t low rv(proj1 Me)A Whole). }
assert(Pass:Yb1 en z bs tx msg fence first).
{ exact(YeA en e z bs tx msg fence first(Ya1 en e _ _ _ _ _ eq_refl)
(YaKe input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re)). }
split.
{ intros own R;exact(Ya1 u t _ _ _ _ _ Eq own
(YsX z u bs tx msg fence first own hp top(Pass own R)Hframe)). }
split.
- refine(Ygn en z t tx msg _(Y9V z t bs pl rows n bo arr tx log builder msg fence first hp
G(proj1(proj1 It))Ptr(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)
(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte)(fun a _=>Last a))).
split;[exact(Msg 32 ltac:(lia))|].
intros Links0;exact(proj2(proj2(proj2(Yc5X input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re)Fields(proj2(Ygl en e tx msg eq_refl)Links0)))).
- refine(Ya9s en z t bs tx msg fence first Pass _(Yayt z t _ _ _ _ _ hp Ptr(fun a _=>Last a))).
intros own R b0 len Own Fit a C.
refine(Seen own(Ya1 en e _ _ _ _ _ eq_refl own R)b0 len Own a C _).
unfold YA in C;lia.
Qed.
End QbrB.

Module QbjQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QbJ9 Qc0e QaPZ QcHu QhC QaeS QWp QarQ QeD Qdu3 Qa9H QbrB Qvg Qas QY QT QU Qke Qb8 Qan QZ Qap QTN Qaj QaD QQ Qa6 QgR QOR Qab Qai QJ Qac QbA Q9n Qaa QmP QN QkW QG Qad Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Theorem YaDu input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Live ev rec a post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\
Yj post ev 216=Yj x ev 216 /\
YeG pre post bs tx msg fence first /\
(forall key,Ywu pre(Y8(memory pre)ev 168)key ->
Ywu post(Y8(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct Mode as[Mode|Mode].
{ exact(YgEE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run). }
assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_ & Lz & High).
split.
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lz).
- destruct Le as(((Reg & St & _) & _ & (Ix & Fields & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YkJ g bs tx msg fence first target Key Read)as(Tk & Bk).
destruct L as((_ & (_ & aa & ak & Linked) & _) & _).
pose proof(YfD9 pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr AtG Sp ltac:(lia)Run)as(_ & _ & _ & _ & Preserve & _).
split.
+ intros q I;transitivity(memory x q).
* change(memory z q=memory g q);apply High;lia.
* apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yq in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yiz pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))
ltac:(intros key _;rewrite <-(proj1 Frame);reflexivity)
ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia])).
exists owns;exact(conj(YgR z post bs tx msg fence first owns eq_refl(Preserve owns Rg))(fun _ _ H=>H)).
- intros key Safe.
destruct(YkKv input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fr AtG Sp ltac:(lia)Run)as(_ & AtZ).
pose proof(proj1 Linked)as(hp & _ & _ & _ & H & _ & Hi & _).
assert(Hg:Yo g hp)by(change(Yo x hp);unfold Yo;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Path))as Mg.
destruct(Yarg g z(w2n hp)val(proj1 Mg)
(ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Grow & _).
exact(Yhn8 pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
* change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Loss.
End QbjQ.

Module QbKf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QIQ QDj QhC Qbch QE0 QPl QbJ7 QaeS Qc0p QazK QJ3 QWp QarQ QeD Qb9 Qa9H QbrB Qvg Quw Qas QT Qa2 QU Qb8 Qan QaK QZ Qap QFC QGB QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN Qaq QkW QdY QG QaT Qa7.
Open Scope N_scope.




Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem YeWQ input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Live ev rec a u /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns & R & Own)Run.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(YkJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgF z u _ _ _ _ _ addr Keep).
apply(Yk7 bs tx msg fence first g z addr Preserve).
exact(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14)
(Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybw0 input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
Yaw t ev rec /\
YmC u t bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg[Sep|Key]LiveU Run.
{ exact(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path Order Before After Layout Fr Gap M Arg Sep LiveU Run). }
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct LiveU as(((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
destruct(Ya3n u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Key Run)
as(New & NewIndexes & NewFloor & NewLinks & Pass & High & Message).
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YIs u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbD key _(Ybw key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(YeK u ev rec Stack)as(sp & _ & Low & Cap').
intros q BoundQ;apply High;lia. }
split.
- exact Pass.
- split.
+ intros i I;apply Message;unfold YA;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+ split;apply NewLinks;cbn[QaT.tx_rows List.In];tauto.
Qed.
End Loss.
End QbKf.
