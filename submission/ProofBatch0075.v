From Candidate Require Import ProofBatch0054 ProofBatch0055 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0043 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0056 ProofBatch0057 ProofBatch0027 ProofBatch0007 ProofBatch0012 ProofBatch0030 ProofBatch0061 ProofBatch0073 ProofBatch0062 ProofBatch0058 ProofBatch0070 ProofBatch0063 ProofBatch0025 ProofBatch0003 ProofBatch0020 ProofBatch0069 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0071 ProofBatch0066 ProofBatch0019 ProofBatch0008 ProofBatch0011 ProofBatch0041 ProofBatch0028 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0067 ProofBatch0045 ProofBatch0068 ProofBatch0060 ProofBatch0072 ProofBatch0065 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaF7.
Import QaA QCt Qbo.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import QZ Qfy Qck.
Import QaG QfY QiW QbJ Qcg Qs1 QbK.
Definition YeSM {F}(s:state 64 F)bo:=exists bs pl rows n arr,
sourceBase<=w2n bs /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YEJ s bs pl rows n bo arr /\
w2n YF<=w2n bs /\w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n bo.
End QaF7.

Module QanZ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbn.
Import QaF7 QakO.
Theorem YbIo input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first bo,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\
FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\YeSM first bo /\
(first=sys \/Y0G Yk9 b YqL first sys).
Proof.
intros D start Sys Cut U P.
destruct(YajB input ctxt s0 k sys lower D Sys Cut U P)as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(YmH input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ybwg b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & Bs & _ & _ & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Fields & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End QanZ.

Module QKt.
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

 
Fixpoint psize(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>S(psize a+psize b)
|Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a)
|_=>1 end.
Definition YrA f(b:prog 64):bool:=match FLOOKUP Yi f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a
|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b
|conditional_yes::r,If _ a _=>route_distinct r a
|conditional_no::r,If _ _ b=>route_distinct r b
|declaration_tail::r,Dec _ _ _ b=>route_distinct r b
|binding_tail::r,DecCall _ _ f _ b=>YrA f b &&route_distinct r b
|_,_=>false end.
Lemma YdtK {F}(s:state 64 F)f args b1 ls1 rt1 b2 ls2 rt2:
QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2 /\ls1=ls2 /\rt1=rt2.
Proof. intros(v1 & A1 & L1 & _)(v2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma YbYv {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YrA f b=false.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold YrA.
destruct(FLOOKUP Yi f)as[[ps[body r]]|];[|discriminate L].
destruct(_ && _)%bool;[injection L as -> _ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma YlkR {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma YlkS {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma YlkI {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as <-;reflexivity.
Qed.
Lemma YhaY {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma YlkE {F} k sh f args q(s u1 u2:state 64 F):code s=Yi ->YrA f q=true ->
child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>rewrite(YbYv _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1 & l1 & r1 & v1 & z1 & E1 & V1 & ->).
destruct(L _ R2)as(b2 & l2 & r2 & v2 & z2 & E2 & V2 & ->).
destruct(YdtK _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- & _).
rewrite V1 in V2;injection V2 as <- <-;reflexivity.
Qed.
Strategy opaque[YrA].
Theorem YdvZ {F} ds:forall p(s t1 t2:state 64 F)q,code s=Yi ->route_distinct ds p=true ->
follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_ & <-);destruct F2 as(_ & <-);reflexivity|].
destruct F1 as(b1 & u1 & D1 & R1 & T1);destruct F2 as(b2 & u2 & D2 & R2 & T2).
rewrite D1 in D2;injection D2 as <-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as <-;cbn[route_distinct]in Dst;
try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(YlkR _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(YlkS _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
- rewrite(YhaY _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
- rewrite(YhaY _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
- rewrite(YlkI _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
- rewrite(YlkE _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _(Ye5 _ _ _ _ C R2)Dst T1 T2).
Qed.

 
Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaE YKZ sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>YKZ p &&sys_allowed f &&excludes_site YKZ sys_allowed q
|seq_first::r,Seq a b=>negb(YKZ p) &&excludes_site YKZ sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(YKZ p) &&excludes_site YKZ sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(YKZ p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(YKZ p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YKZ q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(Ye5 _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Ye5 _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route YKZ(Yh guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true /\ route_distinct sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true /\YKZ Yg0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Yd08 {F}(sys w1 w2:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 w1 ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(YdvZ _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QKt.

Module QQZ.
Import Qaz.
Import QaW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import SourceSemantics.
Import Qab Qaj QaO.
Import lemmas.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import alignment.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbD QU.
Import Qdy QaZ.
Import QQ.
Import Qbz.
Import QjX Qaz.
Import QaW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import SourceSemantics.
Import Qab Qaj QaO.
Import lemmas.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import alignment.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QBs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import extra.
Import asm.
Import Qdy.
Import Qir Qc1.
Import Qaz.
Import QaW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import SourceSemantics.
Import Qab Qaj QaO.
Import lemmas.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import alignment.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import QjX.
Import extra.
Import asm.
Import QbX QgJ Qb4 QBs Qui.
Import QaW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import SourceSemantics.
Import Qab Qaj QaO.
Import lemmas.
Import Qau Qan Qc8.
Import Qac.
Import Qaz.
Import Qb4.
Import QaT.
Import alignment.
Import Qbn.
Import QbX.
Import Qcp.
Import QgJ.
Import QDX Qrx Qip.
Import extra.
Import asm.
Import Qbs.
Import Qn4.
Import alist.
Import QDX Qip.
Import QKt.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].

 
Lemma Yk7X {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma YhJW {F} k sh f args q(s u:state 64 F):code s=Yi ->YrA f q=true ->
child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh /\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>rewrite(YbYv _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::YFr.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Ydcb {F}(sys sc:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 sc ->
exists mid ls rt ev ef,evaluate(Qc1.fresh_tx_call,sys)=(None,mid) /\
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt /\
evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Y2q mid /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YkT(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\
follows_route YFr YkT(set_var(strlit "code")ev(set_locals(locals mid)ef))Yg0 sc.
Proof.
intros C R;destruct sys_route_checked as(Chk & Dst & Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(Yh guestFn_process_unchecked_system_transaction)with(Seq Qc1.fresh_tx_call Y2q)in Route,Dst,R|-*.
destruct Route as(b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & Rest).
cbn[descend]in D1;injection D1 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(Yk7X _ _ _ _ D0 R1)as Fresh.
change Y2q with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YkT)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(Ye5 _ _ _ _ C R1)as Cm.
destruct(YhJW _ _ _ _ _ _ _ Cm Db R2)as(body & ls & rt & ev & ef & Ent & Run & _ & ->).
assert(Eb:body=Yh guestFn_ext_code_of).
{ destruct Ent as(vs & _ & L & _);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.

Lemma YcPW {F}(x:state 64 F)ls rt:code x=Yi ->
QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->
exists target,Ya x(strlit "target")target /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye4 v(eq_sym Sh))as(w & ->);exists w;split;[exact V|].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 


 
End QQZ.

Module Qarp.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].

 
End Qarp.

Module QbNS.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.
Import QKt.
Import QQZ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbn.
Import QaF7 QakO.
Import QaA QCt Qbo.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import Qa6.

Import QaG QfY QiW Qs1 QbK.
Import Q6N.
Import QanZ QaF7 Qdh QaN.
Import QKt QQZ Qarp.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].

 
End QbNS.

Module Qaho.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaQ QG Qag.
Import asm.
Import QU.
Import QfD Qc2.
Import QbB.
Import Qaf.
Import Parameters.
Import QaU QaZ Qa8 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD.
Import Qdy.
Import Qft.
Import Qcl.
Import extra.
Import option.
Import list.
Import Qch.
Import Qf0.

Import QdE.
Import Qai.
Import QY.
Import QmN.
Import Qfc.
Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qdy Qadh Q8I Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem YeWh {F}(start x:state 64 F)msg:code start=Yi ->
reached QG.entry_call start YnZ x ->Ya x(strlit "msg")msg ->
exists en,reached QG.entry_call start Ycl en /\Ya en(strlit "msg")msg /\Yx x=Yx en /\reached Ycl en YnZ x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(Yks _ _ _ _ _ A C Site eq_refl)as(s1 & At1 & E1).
destruct(Yks _ _ _ _ _ B C At1 eq_refl)as(s2 & At2 & E2).
destruct(Yks _ _ _ _ _ D C At2 eq_refl)as(s3 & At3 & E3).
destruct(Yks _ _ _ _ _ G C At3 eq_refl)as(en & At & E).
assert(Path:reached Ycl en YnZ x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YaUL YaHC)en YaHC s3)in E.
inversion E;subst;match goal with R:evaluate(YaUL,_)=(None,_) |- _=>apply YcN7 in R;subst end.
unfold YaHC in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold Yb5T in E2;inversion E2;subst;unfold Yb5U in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YgPs {F} mark fn body arg sites(start en:state 64 F):
YbDE mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->
exists p s m,List.In p sites /\reached QG.entry_call start p s /\Ya s arg m /\Ya en(strlit "msg")m /\Yx en=Yx s /\reached p s body en.
Proof.
intros((D & P) & Header & Off & Initial & Fn & Only & Args)C R.
destruct(Ygb _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YaCu in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc9 _ _ _ _ _ C At Marked)as Member;change(List.In p(YWL fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- <-|discriminate].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye4 v(eq_sym Sh))as(m & ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qaho.

Module QaQt.
Import QZ.
Import QCy.
Import Qbo QaA.
Import QdE.

Import QaQ.
Import Qaz.
Import QaW.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbt QU.
Import Parameters.
Import QG Qag QQ.
Import Qaa QbH QaZ Qa8 Qad Qae.
Import SourceSemantics.
Import Qab Qaj Qbb QaO.
Import QdD.

Import lemmas.
Import Qau QY Qan Qc8.

Import QaN.
Import Qaw.

Import Qb2.

Import Qdm Qdh Qac.

Import Qa9 Qar Qb4.
Import QaT.

Import alignment.
Import Qb5 Qbn.
Import QbX.

Import QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0 Qdy.
Import QmN QLi Q9m Qo8.
Import Q7R Qft Qfc.

Import Qkj.
Import Qa2.

Import Qcl.

Import extra.
Import option.

Import Qas Qi9.

Import QCt.

Import QhL.
Import asm.
Import list.
Import alist.

Import Q7v.

Import QfD.

Import Qf0.
Import Qnc.

Import QDD.

Import QbA.

Import Q8o.

Import Qadh.
Import QtI.

Import Qsi.
Import Qcj QaeH.


Import Qrw.

Import Q36.
Import Qaep.

Import ffi.

Import Qc1.

Import QjX.
Import QBs.

Import QFq.
Import Qdh QaN.
Import QI9.

Import QKt.
Import QQZ.

Import QanZ.

Import Qas.
Import QaW.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbt QU.
Import Parameters.
Import QG Qag QQ.
Import Qaa QbH QaZ Qa8 Qad Qae.
Import SourceSemantics.
Import Qab Qaj Qbb QaO.
Import QdD.

Import lemmas.
Import Qau QY Qan Qc8.

Import QaN.
Import Qaw.

Import Qb2.

Import Qdm Qdh Qac.
Import Qaz.
Import Qa9 Qar Qb4.
Import QaT.
Import Qbn Qb5 QjX.
Import alignment.
Import QFq.





Import Qc1.
Import QI9 QhW Qas Qbn QbX.
Import QKt QQZ.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].

 
Definition YfvP {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=
exists hp items,Yo s hp /\List.Forall2(YaP s bs)(block_rows++[YaC])items /\
YdC s hp(Ybp bs pl rows n log bo arr region hp)items /\List.NoDup(map Yv items) /\
forall b len,Ybp bs pl rows n log bo arr region hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.




Theorem YiR4 {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YfvP s bs pl rows n bo arr log region ->
exists hp stop old fresh,Yo s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy /\
List.Forall2(YaP t bs)(block_rows++[YaC])old /\List.Forall2(YaP t hp)tx_rows fresh /\
List.NoDup(map Yv(old++fresh)) /\YdC t stop(Yda(Ybp bs pl rows n log bo arr region hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,Yda(Ybp bs pl rows n log bo arr region hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp & old & H & Bind & Group & Unique & Bounds).
destruct(YtK start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YaJQ t hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(Ybn8 s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(Ydc0 s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+ apply(YbYM s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem YiR5 {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YfvP s bs pl rows n bo arr log region ->exists tx,YaV t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(YiR4 start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)
as(tx & hp & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.


Import QhL.
Import Qaho.





 
End QaQt.

Module QcXr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.

Import Qwk QA9 Qn0 Qbv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section Prefix.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Yk8 bo arr pl rows n bs cells s).






End Prefix.
End QcXr.

Module Qkg.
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
Import QJ Qaf Qaa Qbu QaM.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply Yn;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qkg.

Module QaGV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.


Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.

Import QcXr QA9 Qb7 Qbe Qd1 Qyb Qdf QCx QKz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 




Definition YgFj:=map strlit["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition YaC3 f:=existsb(fun k=>bool_decide(f=k))YgFj.
Example prefix_readers_checked:forallb(arithmetic_reader 8)YgFj=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycv9 {F}:@read_env F YaC3.
Proof.
intros f R;apply(YbP 8);unfold YaC3 in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition Ykeg f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition Ye0J(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only YaC3 p || Ye0J p.
Definition prefix_callee f:=YaC3 f || Ykeg f.

Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=
if mark p then[]else match p with
|Seq a b=>inl a::spine_pieces mark b |Dec _ _ _ b=>spine_pieces mark b |DecCall _ _ _ _ q=>inr p::spine_pieces mark q |_=>[]end.
Definition Yc1K leaf callee(x:prog 64+prog 64):=match x with
|inl a=>YeM leaf callee a |inr(DecCall _ _ f _ _)=>callee f |inr _=>true end.
Definition YgDa leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a |inr q=>[q]end.
Definition YaEm leaf mark p:=flat_map(YgDa leaf)(spine_pieces mark p).

Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem YdYq p:
forallb(Yc1K leaf callee)(spine_pieces mark p)=true ->
(forall q,List.In q(YaEm leaf mark p) ->leaf q=true ->YdX root start P q) ->
(forall q f args,List.In q(YaEm leaf mark p) ->callee f=true ->YJ q f args ->YcC root start P q f args) ->
spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold YaEm in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;
destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map Yc1K YgDa]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A & B);split.
+ apply(Ych0 root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+ apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A & B);split.
+ apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+ apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.

Import Qr1 QnZ Qkg.



Section Ordinary.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Yk8 bo arr pl rows n bs cells s).
Definition YkdB(s:state 64 F):=inv s /\mapped s /\be s=be start.
 
Definition YkdK(s:state 64 F):=exists t,Yx t=Yx s /\YkdB t.







Local Abbreviation sites:=(YaEm prefix_leaf Yov(YdF false)).
 


End Ordinary.
End QaGV.

Module Qaik.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.
Import Qdf.
Import Qd1.
Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.

Import Q7m Qwl QBy QdK QbP QaS.
Import QaGV QA9 QagF Qabg Qax Qck QnZ Qd4 Qb7 Qah ProtectedGlobal Qbv Qr1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.


Lemma Ykdv {F}(s:state 64 F)bo arr pl rows n bs cell idx:
YbO s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
YHV s bo arr idx.
Proof.
intros(_ & (j & J) & _)Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(YanA _ _ _ _ J).
Qed.
Lemma YkdR {F}(s:state 64 F)bo arr idx:
YHV s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.

 
Definition YfWZ f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "htab_new").
Definition Ybrw:=map strlit["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition YfW1 f:=existsb(fun k=>bool_decide(f=k))(Ybrw++[strlit "trap_with"]).
Example checked_factory_family:
forallb(YaE(Ycml(strlit "EvmErr"))YfW1)(functions guestAst)=true /\
forallb YfW1 Ybrw=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YcmI(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k YfWZ)(functions guestAst) &&keeps_key k YfWZ b)Yhc.
Example keys_alloc:YcmI(Yh guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.


Example keys_htab:YcmI(Yh guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.

Example keys_te:YcmI(Yh guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:YcmI(Yh guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
 
Definition YfLH:=fold_left Yp4(map strlit["memzero";"te_new";"msg_new"])Yedw.
Lemma YikA {F} low:@YtB(YaG low)F YfLH.
Proof. exact(YoB Yp4(@YtB(YaG low)F)(@YCI _(Ytr low)F)_ Yedw(Yfvx low)). Qed.


Definition Yemb(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition Yema(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma YikB {F}(env:bool)(s t:state 64 F)ret:code s=Yi ->
evaluate(Yema env,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m /\(w2n m<=w2n Yy ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[Yema]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ya6y s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.

Lemma YesB {F}(s t:state 64 F)f args b ls rt r:
code s=Yi ->List.In f Ybrw ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed & Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yeh _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(Yciz _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.

Section Factories.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>Yk8 bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(YkdK start bo arr pl rows n bs cells).







Definition Yaux f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").



 





Local Abbreviation sites:=(YaEm prefix_leaf Yov(YdF false)).






 


End Factories.
End Qaik.

Module QM4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import Qa5g QbH QjW Q5C Qaat QPd Qao9 QLH.
Import QbR3 QaCd Qb8I QasI QYX QaaL Qp5.
Import QLh QZ QY Qak Qaq QcVc QaJ8 QcVd Qct.
Import QKz QnZ Qfy QdT.
 
Theorem YbOe {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->Yo s hp ->YHV s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
let slot:=(arr+idx*n2w 16)%w in
exists next,globals t=globals s |+(strlit "heap_ptr",ValWord next) /\
w2n hp+8<=w2n next<=w2n Yy /\
memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M Hp(oldhp & buf & bs & tab & H & Sk & Lo & Sp & (Bo & BoEnd & (old & Ptr & Fit & Hi) & Flds) & Rows)Ix Run slot.
unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
rewrite Hp in Ptr;injection Ptr as <-.
destruct(Flds 56 arr(or_introl eq_refl))as(_ & A).
destruct(Flds 64 idx(or_intror(or_introl eq_refl)))as(_ & K).
destruct(YeaR s t rv Run)as(len & Len).
destruct(YfqC s t hp len rv M Hp Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->Yaj s bo off w ->Yaj pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }

assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yq;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(YfqA pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G & Count & Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.

Import Qck QbbV.
Lemma Yjla {F}(s t:state 64 F)bo arr idx rv:
mapped s ->YEB s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YEB t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap &
(B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows)Count Run.
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr(or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_ & I).
destruct(YeaR s t rv Run)as(len & Len).
destruct(YgWu s t hp bo arr idx bs tab(journal_output_regions key log bo arr)
len rv M H Hi Len B A I ltac:(lia)Fit Count(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))
(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Rows Run)
as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first[split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.

Import QaL.
Lemma Ya8k {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->Yo s hp ->YHV s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
forall b len,w2n b+len<=w2n hp ->YS b len bo 72 ->YS b len arr 128 ->
forall a,YA b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(YbOe s t hp bo arr idx rv M H Output Ix Run)as(next & G & Span & Count & Keep).
destruct Output as(h & buf & bs & tab & Old & Sk & Lo & Gap & (B & BoEnd & top & Fields) & Rows).
destruct top as(q & Q & Fit & Hi).
unfold Yo in H,Old;rewrite H in Old,Q;injection Q as <-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;
pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold YS in Out,Arr;unfold YA in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.

Import Qar Qbx QcV.
Lemma YkIp {F}(s t:state 64 F)hp bo arr idx rv owns items:
mapped s ->Yo s hp ->YHV s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YdC s hp owns items ->owns bo 72 ->owns arr 128 ->
exists next,Yo t next /\w2n hp<=w2n next<=w2n Yy /\YdC t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(YbOe s t hp bo arr idx rv M H Out Ix Run)as(next & G & Span & Count & Frame).
exists next;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YwA s t hp next owns items Group ltac:(lia)D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready & Apart).
destruct(Yc1 s hp q b len Ready Seg)as(_ & End).
apply(Ya8k s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold YS in *;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold YS in *;tauto.
Qed.
End QM4.

Module QQr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhW QlC Qmu Qbn Qc4 Qa9 Qcb QbW QbM QI9 QZ Qar Qbx QcV QjS Qa4 QaL QbX Qac Qd4 Qad Qbb QaO QbI Qaq QaI QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QM4 Qfy QnZ Qck QdT QQ QG QN QT Qae QjW Qak QY QZ.

Local Lemma YcHw {F}(s t:state 64 F)bs(hp:word64)items:
w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->
(forall a,YA bs 80 a ->memory t a=memory s a) ->
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
List.Forall2(YaP t bs)(block_rows++[YaC])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[YaC])in *.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows YaC List.app List.In]in H.
repeat destruct H as[<-|H];try(vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((Dom & Slot) & Width & Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold Yj in *;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.

Theorem YkIo {F}(s t:state 64 F)bs pl rows n bo arr idx rv:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YEB s bo arr idx ->w2n idx<8 ->
YGz s bs pl rows n bo arr ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YGz t bs pl rows n bo arr /\
forall hp top segments records zones,Yo s hp ->Yo t top ->
Y0K s hp bs segments records zones ->Y0K t top bs segments records zones.
Proof.
intros M Bs J Ix(hp & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)Run.
pose proof(YanA _ _ _ _ J)as Out.
destruct(J)as(old & key & l & bs0 & tab & Old & Sk & L & Cap & Low & Before & End & Gap & Fields & Read).
unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Read as(Bs0 & Tab & Sp & Head & TabEnd & Away & Contents);rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(Ya8k s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(YbOe s t hp bo arr idx rv M H Out Ix Run)as(top & Gl & Grow & Count & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(BoR:YB9 bs pl rows n log bo arr buf bo 72)
by(unfold YB9,Ybp,journal_output_regions,YJu;auto 12).
assert(ArrR:YB9 bs pl rows n log bo arr buf arr 128)
by(unfold YB9,Ybp,journal_output_regions,YJu;auto 12).
destruct(YkIp s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)
as(next & Next & Span & NewGroup).
unfold Yo in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as <-.
assert(Header:forall a,YA bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YS in *;tauto.
- specialize(Away arr 128(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold YS in *;tauto. }
assert(ReadyTop:Yay t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp top _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl D B _).
intros b len a Seg Cell.
destruct(Yc1 s hp r b len(conj Base(conj W(conj Wide Content)))Seg)as(Begin & Bound).
apply(Keep b len Bound);[unfold YS;right;lia|unfold YS;right;lia|exact Cell].
}
assert(Binding:List.Forall2(YaP t bs)(block_rows++[YaC])items)
by(exact(YcHw s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
* exact ReadyTop.
* split;[|exact Scratch].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
-- exact(Apart b len c k(or_introl Prefix)Segment).
-- right;pose proof(Yc1 s hp r c k Ready Segment)as(_ & Bound);lia.
-- exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros h z segments records zones Old Top(Peers & IndexView).
unfold Yo in Old,Top;rewrite H in Old;injection Old as <-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as <-.
split.
+ intros other B' R' q In.
assert(other=items)by(exact(Yt9 t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+ intros q Name Q.
assert(q=r).
{ apply(Ya6 t top top q r(YaO t top q Q)
(YaO t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QQr.

Module QXF.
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
Import Qak QcN Qck QZ QdT QY QjW QnZ QaF Qbc Qaf QU Qau QJa QaJb Qae Qaq QN QaL Qgk Qad.
Open Scope N_scope.

Lemma YgOr {F}(s t:state 64 F)bo off name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
evaluate(accumulate off name,s)=(r,t) ->
globals t=globals s /\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[Ya7(strlit "bo")off;Var Local name]:exp 64)in *.
pose proof(Ydy s(strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;auto].
destruct(Yxb s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _ <-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QXF.

Module Qcr9.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QnZ QKz QdT Qfy Qaq QmI.
Lemma YhCd {F}(s t:state 64 F)off v bo arr idx:
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->
Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
YHV s bo arr idx ->YHV t bo arr idx.
Proof.
intros Before O Run(hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
pose proof Rows as(B & Slot & Floor & TabGap & Fit & Sep & Shape).
pose proof(Sep bo 72(or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold YS in Apart.
pose proof(YbTP s t bs off tab v B O ltac:(lia)Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (old & Pr & Span & Hi) & V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply Yq;pose proof(w2n_lt old);lia).
unfold Yj;rewrite(proj2(YbTP s t bs off _ v B O ltac:(rewrite Addr;lia)Run));exact W.
- apply(Ydj0 s t hp bs tab _ Rows ltac:(now rewrite G)Dom Byte).
intros a Room _;exact(proj2(YbTP s t bs off a v B O Room Run)).
Qed.
Lemma Yi4n {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(YvQ,s)=(None,t) ->
YHV s bo arr idx ->YHV t bo arr idx.
Proof.
intros Before M Run S;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(YaDE z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(YhCd en z(n2w 1)val bo arr idx);[exact Before|unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(YaDE s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qcr9.

Module QvY.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QmI Qcr9 QSi QnZ Qaob QgG QdT Qrw.
Import Qb7 Qck QY.
Lemma YUf {F}(s:state 64 F)bo arr pl rows n bs cell idx:
YbO s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
YHV s bo arr idx.
Proof.
intros(_ & (j & J) & _)Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(YanA _ _ _ _ J).
Qed.
Lemma Ya8m {F}(s:state 64 F)bo arr idx:
YHV s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
End QvY.

Module QYG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhW QlC Qmu Qbn Qc4 Qa9 Qcb QbW QbM QI9 QZ Qar Qbx QcV QjS Qa4 QaL QbX Qac Qd4 Qad Qbb QaO QbI Qaq QaI QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QM4 Qfy QnZ Qck QdT QQ QG QN QT Qae QjW Qak QY QZ.

Import QXF QcN QQr Qbc.

Theorem Ydl8 {F}(s t:state 64 F)bs pl rows n bo arr hp top:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YA bs 80 a ->memory t a=memory s a) ->
(forall log buf items,YdC s hp(YB9 bs pl rows n log bo arr buf)items ->
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
forall q,List.In q items ->Yay s hp q ->
forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv q)) ->
Yay s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YGz s bs pl rows n bo arr ->
YGz t bs pl rows n bo arr /\forall parts records zones,
Y0K s hp bs parts records zones ->Y0K t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix
(h & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Next:YdC t top(YB9 bs pl rows n log bo arr buf)items).
{ apply(YwA s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy & Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:Yay t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp top _ _ _(table_lanes r)_ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index(conj Base(conj W(conj Wide Content)))b len Seg a Cell). }
assert(Binding:List.Forall2(YaP t bs)(block_rows++[YaC])items)
by(exact(QQr.YcHw s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
* exact(Apart b len c k(or_introl Prefix)Segment).
* right;pose proof(Yc1 s hp r c k Ready Segment)as(_ & Bound);lia.
* exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros parts records zones(Peers & IndexView).
split.
+ intros other B' R' q In.
assert(other=items)by(exact(Yt9 t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+ intros q Name Q;assert(q=r).
{ apply(Ya6 t top top q r(YaO t top q Q)
(YaO t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QYG.

Module QYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhW QlC Qmu Qbn Qc4 Qa9 Qcb QbW QbM QI9 QZ Qar Qbx QcV QjS Qa4 QaL QbX Qac Qd4 Qad Qbb QaO QbI Qaq QaI QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QM4 Qfy QnZ Qck QdT QQ QG QN QT Qae QjW Qak QY QZ.

Import QXF QcN QQr Qbc.

Import QYG.
Theorem YhW7 {F}(s t:state 64 F)bs pl rows n bo arr hp top low:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YGz s bs pl rows n bo arr ->
YGz t bs pl rows n bo arr /\forall parts records zones,
Y0K s hp bs parts records zones ->Y0K t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(Ydl8 s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a[L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:YB9 bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))
by(unfold YB9,Ybp;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_ & Sep).
pose proof(Yc1 s hp q b len Rdy Seg)as(Min & Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep(n2w 88)(w2n bs+80-88)b len Front Seg);unfold YS in Sep;
change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Key & _ & Order & R & _).
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(q=r)by(apply(Ya6 s hp hp q r(YaO s hp q Ready)
(YaO s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(Yc1 s hp r b len Ready Seg)as(Begin & Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End QYH.

Module QYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Lemma YfAK {F}(s t:state 64 F)hp top bs tab owns:
Yxu s hp bs tab owns ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w ->
(forall a,Yay s hp(YlX tab a) ->forall b len,
YV(YlX tab a)b len ->forall x,YA b len x ->memory t x=memory s x) ->
Yxu t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(Yedn s hp bs tab owns R)as(a & Ready & Apart).
destruct Ready as(Base & Width & Wide & Content).
assert(New:Yay t top(YlX tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content)))b len Seg x In). }
destruct R as(Bs & (D & W) & Floor & Gap & Fit & Sep & _).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold Yj in *;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(Yd8V t top tab a owns New Apart).
Qed.
Theorem YhWG {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,YA bs 80 a ->memory t a=memory s a) ->
(forall log buf items,YdC s hp(YB9 bs pl rows n log bo arr buf)items ->
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
forall q,List.In q items ->Yay s hp q ->
forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv q)) ->
Yay s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall tab,Yj s bs 72=Word tab ->forall a,Yay s hp(YlX tab a) ->
forall b len,YV(YlX tab a)b len ->forall x,YA b len x ->memory t x=memory s x) ->
(forall dir parts records zones floor,YcF s hp dir parts records zones ->
Y0K s hp bs parts records zones ->Yvr dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->Ycr parts records zones cell 8 ->
forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys(Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yhc;cbn[List.In];tauto.
destruct(Ydl8 s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite OutputWord;[exact Value|destruct In as[[= E _]|[[= E _]|[]]];lia].
* apply(YfAK s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(YoN s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Buf|auto].
Qed.
End QYQ.

Module QwL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell :word 64 ->Prop:=
| read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell(pl+n2w off)%w
| read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell(bo+n2w off)%w
| read_block a:YA bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a
| read_table tab b len a:Yay s hp tab ->YV tab b len ->YA b len a ->
((exists log buf items,YdC s hp(YB9 bs pl rows n log bo arr buf)items /\
List.Forall2(YaP s bs)(block_rows++[YaC])items /\List.In tab items) \/
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv tab)) \/
exists dir arrays,Yj s bs 72=Word dir /\tab=YlX dir arrays) ->
catalog_read_word s hp bs pl rows n bo arr cell a
| read_directory dir parts records zones floor b len a:YcF s hp dir parts records zones ->
Y0K s hp bs parts records zones ->Yvr dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->Ycr parts records zones cell 8 ->
Yea s hp dir parts records zones b len ->YA b len a ->
catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem YhWR {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(YhWG s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma YegE {F}(s:state 64 F)hp bs pl rows n bo arr cell:
Yo s hp ->YbO s bo arr pl rows n bs cell ->
forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp((Bs & PlLo & PlEnd & _) & (idx & h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read) & _).
unfold Yo in Old;rewrite Hp in Old;injection Old as <-.
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
destruct Out as(_ & _ & (q & Ptr & Fit & _) & _);unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold YA in C;lia.
- destruct(Yc1 s hp r b len Ready S);unfold YA in C;lia.
- pose proof(YmL s hp dir parts records zones Cat b len Piece);unfold YA in C;lia.
Qed.
End QwL.

Module Qafg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.


Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.
Import QaGV Qaik QA9 QwL QagF Q7m Qah Qb7 Qbv Qbu QaM QcXr Qbe Qd1 Qyb Qdf QCx QKz Qkg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section Frozen.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>Yk8 bo arr pl rows n bs cells s).
Definition YbrV(t:state 64 F):=
mapped t /\be t=be m /\(exists top,Yo t top /\w2n h0<=w2n top<=w2n Yy) /\
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,Yx x=Yx t /\YbrV x.
Lemma frozen_same s t:Yx t=Yx s ->frozen s ->frozen t.
Proof. intros E(x & Ex & Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:Yl t=Yl s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold Yx;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma YIt t:mapped t ->be t=be m ->frozen t ->YbrV t.
Proof.
intros Mt Bt(x & E & (Mx & Bx & (top & Top & Span) & Reads & Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yo;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma YN8 t:YbrV t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.

Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:Yo m h0.

Lemma Yevx t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(YIt t Mt Bt Ft)as(_ & _ & (top & Top & Lo & Hi) & Reads & Keys).
destruct Im as(Out & All);destruct Cells as(c0 & C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->YbO t bo arr pl rows n bs c).
{ intros c Hc;apply(YhWR m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt);
[exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(Ykdv t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold Yj;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(YkdR m bo arr _ Out).
Qed.

Lemma Ya4z c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(YegE m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.

 
Lemma YbrX u t hu:YbrV u ->Yo u hu ->mapped t ->be t=be m ->
(exists top,Yo t top /\w2n hu<=w2n top<=w2n Yy) ->
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YbrV t.
Proof.
intros(_ & _ & (top & Top & Lo & _) & Reads & Keys)Hu Mt Bt(top' & Top' & Lo' & Hi')Low K.
unfold Yo in Top,Hu;rewrite Hu in Top;injection Top as <-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Ya4z c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
 
Lemma YaHs u t:YbrV u ->mapped t ->be t=be m ->globals t=globals u ->
(forall a,w2n a<w2n h0 ->memory t a=memory u a) ->YbrV t.
Proof.
intros(_ & _ & (top & Top & Span) & Reads & Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yo;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Ya4z c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.

 
Lemma Ybbl {F}(u t:state 64 F)f args b ls rt ret hu:
Yaux f=true ->mapped u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yo u hu ->w2n hu<=w2n Yy ->
(exists top,Yo t top /\w2n hu<=w2n top<=w2n Yy) /\
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold Yaux in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs & _ & L & _).
assert(Body:exists g,(exists ps sh,FLOOKUP Yi f=Some(ps,(Yh g,sh))) /\YcmI(Yh g)=true /\
(f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=YNN k) /\
(f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=Yemb env /\Yh g=Yema env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g & (ps & sh & Fn) & Kg & Blk & Ctor).
assert(Eb:b=Yh g)by exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 Yhc ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold YcmI in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);
apply Bool.andb_true_iff in Kg as(Cl & Sf).
exact(Yao _ _ Cl(Yh g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(YaFL k u t args b ls rt ret(w2n hu)(Y4p(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(YaFL k u t args b ls rt ret(w2n hu)(Y4p(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Ctor Fc)as(env & -> & _).
assert(Floor:YfLH(Yemb env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(YikA(w2n hu)(Yemb env)Floor vs b ls rt L'(dec_clock u)t ret Mu
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(YaFL k u t args b ls rt ret(w2n hu)(Y4p(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(YaFL k u t args b ls rt ret(w2n hu)(Y4p(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Ctor Fc)as(env & _ & Eg);rewrite Eb,Eg in Run.
destruct(YikB env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p & P & Keep).
assert(Hs:Yo(set_locals ls(dec_clock u))hu)by exact H.
unfold Yo in P,Hs;rewrite Hs in P;injection P as <-.
intros a Lo;exact(Keep Limit a Lo).
Qed.

Local Abbreviation full:=(YdF false).
 
Local Abbreviation body:=(before_mark Yov(YdF false)).
Local Abbreviation sites:=(YaEm prefix_leaf Yov body).





 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variable target:prog 64.


End CutSpine.

Section Sites.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Hypothesis H0:Yo m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).






End Sites.

 
End Qafg.

Module QahG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.
Import Qdf.

Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.
Import Qafg QaGV Qaik QA9 QwL Qa3 Qcw QcG Qct QcI Qdg Qd8 Qax Qbu Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Yay2 f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit["te";"m";"al_addrs"].
Definition Ybfb(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition YaN8(p:prog 64):=match p with panLang.Store a _=>Ybfb a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition YaWu(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition Yevc(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env && (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env |_=>false end.
Lemma Yf1c env(a:exp 64):Yevc env a=true ->
(exists x,a=Var Local x /\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env /\w2n w<=4096).
Proof.
unfold Yevc;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H & Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k & In & E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a && fr(YaWu a env)b
|If _ a b=>fr env a && fr env b
|While _ b=>fr(YaWu b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if Yay2 f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(Ybfb a) || Yevc env a
|_=>true end.
Definition YaVB {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n Yy.
Lemma YaVC {F}(s u:state 64 F)low env pr:YaVB low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->YaVB low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I & Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

 
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=Yi ->Yay2 f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
Yo s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs & _ & L & _).
assert(Hs:Yo(set_locals ls(dec_clock s))hp)by exact H.
unfold Yay2 in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(YdY _ _ _ _ _ _ _ _ Yet L')as(nv & _ & Ln & ->).
destruct(YdK(set_locals ls(dec_clock s))u nv val C ltac:(unfold Ya;exact Ln)Run)
as(p & P & _ & _ & -> & _).
unfold Yo in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(Yai _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold Yo in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(Yai _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(Ya6y(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold Yo in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\low<=w2n hp<=w2n Yy.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->YaVB low env s ->lchild p s q u ->
exists env',fr env' q=true /\YaVB low env' u.
Proof.
intros At A O L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(YaVC s _ low env _ O);intros k K;apply YgK;exact(Yru x k K)].
- exists env;split;[tauto|exact O].
- exists(YaWu p env);split;[tauto|apply(YaVC s u low env _ O)].
intros k K;exact(YeV k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(YaWu p env);split;[exact A|apply(YaVC s _ low env _ O);intros k K;reflexivity].
- exists(YaWu p env);split;[cbn[fr];unfold YaWu;rewrite filter_idem;exact A|].
apply(YaVC s u low env _ O);intros k K.
rewrite(YeV k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(YaVC s _ low env _ O)].
intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
- exists(if Yay2 f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:YaVB low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(YaVC s _ low env _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(Yay2 f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->YaVB low env e ->lreach b e q u ->
exists env',fr env' q=true /\YaVB low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark Yov(YdF false)).
Local Abbreviation sites:=(YaEm prefix_leaf Yov body).

 
Fixpoint Yana(p:prog 64):bool:=YaN8 p || match p with
|Seq a b|If _ a b=>Yana a || Yana b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yana b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>Yana b |_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[]end
|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad || existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l)end.
Definition YjCQ:=Eval vm_compute in iter 40(map fst(filter(fun d=>Yana(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f YjCQ).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(YaE YaN8 clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(YaE no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition YaEK(p:prog 64):=match p with DecCall _ _ f _ _=>Yay2 f|_=>false end.
Example tracked_observer_checked:forallb(YaE YaEK Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:YBT body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Ybfb a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YDk no_mark clean clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh YaN8 clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT YaN8 clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
cbn[YaN8]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Ybfb a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f args tl s Ls Tf.
destruct(Yo8 YaEK body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u body_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yf1c env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:YyK x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[YyK];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(YamU x _ _ u p Off Lp)|].
rewrite Yq;[lia|change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->Yk8 bo arr pl rows n bs cells m ->
Ybfb a=true ->YdX body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

 
End QahG.

Module Qbzc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz Qa0.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End Qbzc.

Module Qbzd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz Qa0.
Import QaY QnH QcJ QbtE.
Definition Yisi(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a &&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match YyK(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&Yisi e|_=>false end
|_=>false end.
End Qbzd.

Module Qbze.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz Qa0.
Import Qbzc Qbzd QBP QaY.
Import QbtE Qaac.
Definition recipient_choice:=match YhzD with Seq _(DecCall _ _ _ _(Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qbze.

Module QbCP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Definition YcL7:=match find_binding(strlit "h")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yejp:=match YcL7 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ybpz:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition YfGQ:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition YfGP:=discard "keccak256"[Ybpz;YfGQ;loc "h"].
Definition Ydoc:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma Yejo:YcL7=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yejp /\
Yejp=Seq YfGP(Seq Ydoc(YcoL(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem YfGN {F}(s t:state 64 F)ret st pad h out mark frame:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YxZ frame st pad h ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yejp,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 Yejo)in Run.
destruct(YaB YfGP _ _ _ _ eq_refl Run)as(u & Hash & After).
destruct(YaB Ydoc _ _ _ _ eq_refl After)as(v & Copy & Done).
unfold YcoL in Done;destruct(YaB(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ydyv s u _ _ _ C Hash)as(len & Len).
pose proof(YbmN s u Ybpz YfGQ(loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yhv _ _ _ _ Hash)as Lu;pose proof(Yhv _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(Yabp v z mark Cv Mv Release)as(_ & Mem & G).
apply YaDL in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YaHj u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QbCP.

Module Qbrj.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qfk Qakt.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Ygjn {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
Ybq1 s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
apply(Yc6Q entry z dst len ret C);try assumption;
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qbrj.

Module QbNT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Definition Ydoe:=match find_binding(strlit "hl")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition YcL8:=discard "rlp_encode_list_header"[Ybpz;loc "payload"].
Example contract_header_shape:Ydoe=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq YcL8 YcL7).
Proof. reflexivity. Qed.
Lemma Yh8I {F}(s t:state 64 F)buf width:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(YcL8,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s Ybpz=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold Ybpz;cbn[eval extra.OPT_MMAP];rewrite(Ybc _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[Ybpz;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybx2 st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k & _ & _ & G & Mem)end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End QbNT.

Module QbSz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP QbY.
Theorem Yh8G {F}(s t:state 64 F)h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(YcL7,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St & Pad & As & Ap & Left & Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Yejo)in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,Yet in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdK st z(n2w 32)result C eq_refl Allocate)as(p & H & Bound & Lim & -> & Mem & G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yaa h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(YfGN b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|
apply Yav;[discriminate|exact Out]|apply Yav;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yaa h(n2w 32)));lia.
- unfold YxZ,Yh8,YnM;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End QbSz.

Module QbXo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Theorem Yh8H {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Ydoe,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(YaAf YaRP Ya9J(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycro entry z payload result C L Measure)as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaB YcL8 _ _ _ _ eq_refl Next)as(u & Store & Tail).
destruct(Yh8I b u buf width Cb ltac:(apply Yav;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G & Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yhv _ _ _ _ Store)as Loc.
apply(Yh8G u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yo;rewrite Gu;exact Hp.
- exact Fit.
- unfold YbY;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yav;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yav;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(YaHi frame buf(memory b) (memory u)Keep Low).
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End QbXo.

Module QbXp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import Qgk QbXo QSK QSJ.
Definition YcMa:=YLT(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition Yh8L:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)])Ydoe.
Definition Yejq:=Seq YcMa(Seq cursor_advance Yh8L).
Definition Yejn:=match find_binding(strlit "w")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:Yejn=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance Yejq).
Proof. reflexivity. Qed.
Theorem Yh8K {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yejq,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaB YcMa _ _ _ _ eq_refl Run)as(v & Call & Rest).
destruct(YaB cursor_advance _ _ _ _ eq_refl Rest)as(u & Advance & Pay).
assert(Emit:evaluate(YXq(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq YcMa cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbmM s u p(loc "nonce")C P Pr Emit)as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val & last & Sub & Tail & ->).
destruct(Yxb _ _ _ _ Sub)as(payload & ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
apply(Yh8H b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yo u h);unfold Yo;rewrite G;exact Hp.
- change(YbY u st pad frontier);unfold YbY;rewrite G;exact Layout.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "buf") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "out") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "mark") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(YaHi frame buf(memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End QbXp.

Module Qb9r.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Theorem Yh8F {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yejn,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w)in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ya9A entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k & Bound & -> & G & Writes).
change(1<=k<=21)in Bound.
destruct(YaB cursor_advance _ _ _ _ eq_refl Next)as(u & Advance & Tail).
destruct(YaS8 s z u p k P Advance)as(NextP & Gu & Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(Yh8K u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yo;rewrite Glob;exact Hp.
- unfold YbY;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybl(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybl(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Out].
- unfold Ya;rewrite(Ybl(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Mark].
- rewrite Mu;apply(YaHi frame buf(memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb9r.

Module Qbdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Theorem Yh8D {F}(s t:state 64 F)hp out st pad frontier ret frame:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdK a z(n2w 64)tmp C eq_refl Allocate)as(base & At & Space & Lim & -> & Mem & Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=Yaa hp(n2w 64))in *;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v & end_ & V & Tail & ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybc _ _ _ _ Buf)in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in * end.
apply(Yh8F u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold YbY;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yav;[discriminate|exact Buf].
- apply YaS.
- repeat(apply Yav;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qbdg.

Module QX5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.
Import Qdf.

Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.
Import Qafg QahG QaGV Qaik QA9 QwL Qa3 Qcw QcG Qct QcI Qdg Qd8 Qax Qbu Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1 Qah Qabg Q7m QaL Qee Qff Qw3 QbY Qbdg QnG Qbc Qan Qa0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Ya33(e:exp 64):option varname:=match e with
|Var Local x=>Some x |Op asm.Add(Var Local x::_)=>Some x |_=>None end.
Definition YafF(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy")then match args with d::_=>Ya33 d|_=>None end
else if bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")then
match args with[_;_;d]=>Ya33 d|_=>None end else None.
Definition call_names:=map strlit["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match YafF f args with
|Some x=>negb(memb x call_names) || memb x env |None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a && fw(YaWu a env)b
|If _ a b=>fw env a && fw env b
|While _ b=>fw(YaWu b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args && fw(if Yay2 f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args && match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match YafF f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p || match p with
|Seq a b|If _ a b=>has_call_mark a || has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_call_mark b |_=>false end.
Definition YhTh:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition Yafl f:=negb(memb f YhTh).
Example call_clean_marks:forallb(YaE call_mark Yafl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(YaE no_mark Yafl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Yafl body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ya4x:=map strlit["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l))end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::Ya4x).
Definition Yd6l f:=memb f writer_family.
Example writer_family_closed:
forallb(YaE(Ycml(strlit "EvmErr"))Yd6l)(functions guestAst)=true /\
forallb Yd6l Ya4x=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YapN(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition Yi0s:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"memcpy";"keccak256"]).
Definition Yb0f f:=memb f Yi0s.
Example memcpy_keys:YapN Yb0f(strlit "heap_ptr"::Yhc)(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:YapN Yb0f(strlit "heap_ptr"::Yhc)(Yh guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:YapN Yd6l Yhc(Yh guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycbt f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qah.entry_ok k Ycbt)(functions guestAst) &&
keeps_key k Ycbt body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YbSW {F}(s t:state 64 F)f args b ls rt r:
code s=Yi ->List.In f Ya4x ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed & Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yeh _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(Yciz _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.

Lemma YdF5 {F}(u z:state 64 F)args b ls rt r low:code u=Yi ->
QJ.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv /\w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo & Room & Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(YVH en z dv(w2n nv)r ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma YdCf {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=Yi ->
QJ.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a /\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=Y4p R(memory u)).
assert(Perm:YxZ frame st pad ov).
{ unfold YxZ,YnM;cbn[cells frame Y4p].
split;[|split];intros a Ra(Hi & Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(Yazs en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma Yh8J {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=Yi ->
QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->
YbY u st pad YF ->Yo u hp ->w2n hp<=w2n Yy ->
(forall a,R a ->w2n YF<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\Yo z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=Y4p R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(Yh8D en z hp ov st pad YF r frame Cu Hp Fit Layout
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi & Lo);pose proof(Out a Ra);unfold YnM in *;lia)(fun a _=>eq_refl)Run)as(Kept & Hz)end.
exact(conj Kept Hz).
Qed.

 
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\low<=w2n hp<=w2n Yy.
Lemma YlS1 env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->YaVB low env s ->lchild p s q u ->
exists env',fw env' q=true /\YaVB low env' u.
Proof.
intros At A O L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(YaVC s _ low env _ O);intros k K;apply YgK;exact(Yru x k K)].
- exists env;split;[tauto|exact O].
- exists(YaWu p env);split;[tauto|apply(YaVC s u low env _ O)].
intros k K;exact(YeV k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(YaWu p env);split;[exact A|apply(YaVC s _ low env _ O);intros k K;reflexivity].
- exists(YaWu p env);split;[cbn[fw];unfold YaWu;rewrite filter_idem;exact A|].
apply(YaVC s u low env _ O);intros k K.
rewrite(YeV k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(drop key env);split;[exact A|apply(YaVC s _ low env _ O)].
intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
- destruct A as(_ & A);exists(if Yay2 f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:YaVB low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(YaVC s _ low env _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(Yay2 f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem YfkF env q(u:state 64 F):fw env b=true ->YaVB low env e ->lreach b e q u ->
exists env',fw env' q=true /\YaVB low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(YlS1 env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(YaEm prefix_leaf Yov body).
Definition Ycst(args:list(exp 64)):=match args with d::_=>match Ya33 d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition Ygwv(args:list(exp 64)):=match args with[_;_;Var Local x]=>memb x call_names|_=>false end.
Definition Ya0d(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) || Ycst args) &&
(negb(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")) || Ygwv args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Yafl p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YDk no_mark Yafl call_clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Yafl f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh call_mark Yafl call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT call_mark Yafl call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->YJ q f args ->YafF f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yy.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(Yo8 YaEK body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YfkF body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma YbrY u t:YbrV bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,Yo t top /\w2n h0<=w2n top<=w2n Yy) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YbrV bo arr pl rows n bs cells m h0 t.
Proof.
intros(_ & _ & _ & Reads & Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma YdfE(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=Yi ->YapN allow keys(Yh g)=true ->
evaluate(Yh g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold YapN in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(Yh g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:YbY m st pad YF.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(Ya4z bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YF<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

 
Lemma reached_sponge q u:reached body m q u ->YbY u st pad YF.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(Yam _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(Yam _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->Ya33 d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma YbSX q f args:Ya0d q=true ->YJ q f args ->
(f=strlit "memcpy" ->Ycst args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->Ygwv args=true).
Proof.
intros A Here.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ya0d]in A;apply Bool.andb_true_iff in A as(A1 & A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:Ya0d q=true ->YJ q(strlit "memcpy")args ->memcpy_index_ok q args ->
YcC body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YbSW u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(YbSX q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Ycst in Sh;destruct(Ya33 d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:YafF(strlit "memcpy")(d::rest)=Some x)by(unfold YafF;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(YdF5 u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YdfE Yb0f _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Cu).
- exact(YP _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma Yc0e(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as <-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:Ya0d q=true ->YJ q(strlit "keccak256")args ->
YcC body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YbSW u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(YbSX q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:YafF(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n YF)with 2701132496 in Sp2.
pose proof(YdCf u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YF)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(Yc0e u x a1 a2 p vs o Lx Av N2);
split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YdfE Yb0f _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Cu).
- exact(YP _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

 
End QX5.

Module QbXq.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QaM Qci Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import QarF.
Import QOi Qkr.
Import QOq.
Import QaJb Qn0 Qbu Qa8 QqT QcR Qch Qfs QbbZ QbG QbD QAc Qax.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Definition YeqG(high:bool)(q:prog 64):=match high,q with
| false,Store _(RField 0(Var Local k))
| true,Store _(RField 1(Var Local k))=>bool_decide(k=strlit "enc")
| _,_=>false end.
End QbXq.

Module QEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Definition YdGY {F}(s:state 64 F)hp bs pl rows n bo arr dst:=
forall log buf items,YdC s hp(YB9 bs pl rows n log bo arr buf)items ->
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
forall q,List.In q items ->forall b len,YV q b len ->~YA b len dst.
End QEu.

Module QaVa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl QcL Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.


Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.
Import Qafg QahG QX5 QaGV Qaik QA9 QwL Qkb Qbu QaM Qkg Qbe Qd1 Qyb Qdf QCx Qbv QbY Qan QaN Qwk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YdfR(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")|_=>false end.
Definition YaPl p:=Yov p || YdfR p.
Local Abbreviation full:=(YdF false).
Local Abbreviation body:=(before_mark Yov(YdF false)).
Local Abbreviation body_aa:=(before_mark YaPl(YdF false)).
Local Abbreviation sites_aa:=(YaEm prefix_leaf YaPl body_aa).
Example body_aa_cut:body_aa=before_mark YaPl body.
Proof. vm_compute;reflexivity. Qed.











 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem Yemn u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

 



 
Lemma Ykrz {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u /\Yckv YaPl src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark YaPl body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site & Path & Rel);destruct(Yeml _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma YkrA {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(Ykrz m _ u R)as(src & Path & [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(YaPl _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma Ycbr {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YA8 _ _ _ _ Step);lia]. Qed.

 



 
End QaVa.

Module Q7G.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qci Qbu Qde.
Import extra.
Import Qag QaV Qbr QCx.
Import Qhj QaP.
Import Qbv.
Import Qwk QA9.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QfV.
Import Qfh QZ QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qao QbO.
Import QcS Qef Qbb QbI QdR QaO QaI Qda QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qd5.
Import Qhh.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qej.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QanZ QaF7.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QKt.
Import QQZ.

Import QaG QfY QiW Qs1.
Import Q6N.
Import Qarp.
Import Qmu Qbwg QjS QbM.

Import Qc4 QiI QdJ QdU QlC Qrg QhW QM2 QGl Qdc Qp5 QjW QLh.
Import Qd2 QeH Qpv.
Import QF3.
Import QbNS.

Import Qa6z.
Import Qcb QbW.
Import QaQt.
Import Qdf.
Import Qd1.
Import Qs8.
Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QKa.
Import QxT.
Import QvP Qgg.
Import QEy QML.
Import Qcz.
Import QB2 Qow QcW QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq.
Import Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK.

Import Qbp Qce.
Import Q7B.
Import QahA QCW.

Import QSJ QSK QXD QCs Qmo.
Import QIJ Qa71 Qa6B.
Import QbbU QaGs QaaL Q0c.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QYX QbaL.
Import Qaat.
Import QaVa Qafg QahG QX5 QaGV Qaik QA9 QwL Qkb Qbu QaM Qkg Qbv QbY Qan QbI Qco Qa4 QarK QcL Qaw QaN Qbi QG Qiq QcS Qai Qf9 QbG Qjv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma YboG {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(YdF false).
Definition YtG:=Eval vm_compute in match first_mark YaPl(YdF false)with Some p=>p|None=>panLang.Skip end.
Definition YMM:=match YtG with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:YtG=DecCall(strlit "aa")One(strlit "htab_new")(YGh 20 32)YMM.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

 
Lemma Y4b {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YA8 _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark YaPl(YdF false)).
Local Abbreviation sites_aa:=(YaEm prefix_leaf YaPl body_aa).
 
End Q7G.

Module Qcsa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h Q56 Qa3 Qdf Qr8 Qd9 Qnf QaU QEY QX5 QahG Qkb QbXq QEu QAc QaP Qbd.
Lemma YjeK {F}(initial s t:state 64 F)keys:Yawq initial keys s ->
evaluate(YaH1,s)=(None,t) ->Yawq initial keys t.
Proof.
intros(M & Keys & (k & K & R) & W)Run.
destruct(Ygfo s t keys k M Keys K R Run)as(Kv & Room & Keep).
split;[exact(YP _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaP.Ybl(strlit "al_keys")YaH1 eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma YjW0 {F}(initial s t:state 64 F)keys:Yawq initial keys s ->
evaluate(Y74,s)=(None,t) ->Yawq initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ydg2(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Yb2c YaH1)(Ydlb(strlit "i"))))),u)=(None,v))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(x & a & X & A & ->).
destruct(YdH _ _ _ _ _ _ A)as(y & b & Y & B & ->).
destruct(YdH _ _ _ _ _ _ B)as(z & c & Z & C & ->).
destruct(Ya3 _ _ _ _ C)as(d & Loop & Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Yawq initial keys st)by(apply(YeDv initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(YjeL initial _ d keys E Loop)as Mid.
destruct(YcU _ _ _ _ Next)as(w & V & ->).
apply(YeDv initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite YanL by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call Ybgu(snd Ybgs)(panLang.Const(n2w 32))
else copy_call Yb2b(fst Ybgs)(panLang.Const(n2w 20)).
Definition YcVr(p:prog 64):=match p with
|panLang.Call _ f(a::_)=>bool_decide(f=strlit "memcpy") && match Ya33 a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma Ycjn {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites YcVr p).
Proof. intro P;apply(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma Yh9X {F}(initial s u:state 64 F)keys high:
Yawq initial keys s ->lreach(While Yb2c YaH1)s(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Yawq initial keys x ->eval x Yb2c=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(YaH1,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->Yawq initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(YjeK initial(dec_clock x)y keys A E)|exfalso;exact(YfQ YaH1 eq_refl _ _ _ E)]. }
destruct(YcXn _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (Mx & Ks & (k & K & Room) & _) & _ & _ & Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Left|(mid & Put & Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(z & v & Edge & _)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad & _)|[Second|(z & E & Rest)]];[destruct high;discriminate Bad| |].
+ destruct(lreach_first _ _ _ _ Second)as[(_ & ->)|(z & v & Edge & _)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(Yhv _ _ _ _ Put)).
exists k;unfold Ya;rewrite Loc;auto.
+ pose proof(Ycjn _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma YfHh {F}(initial s u:state 64 F)keys high:
Yawq initial keys s ->lreach(While YdCx Y74)s(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Yawq initial keys x ->eval x YdCx=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(Y74,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->Yawq initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(YjW0 initial(dec_clock x)y keys A E)|exfalso;exact(YfQ Y74 eq_refl _ _ _ E)]. }
destruct(YcXn _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & Ax & _ & _ & Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2")One Ydg2(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Yb2c YaH1)(Ydlb(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(acc & _ & D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad & _)|(ns & _ & D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad & _)|(j & _ & D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad & _)|[Loop|(z & _ & Inc)]];[destruct high;discriminate Bad| |].
- eapply(Yh9X initial _ u keys high);[|exact Loop].
apply(YeDv initial x _ keys Ax(proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(Ycjn _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qn0 Qa8 QaVa QaGV QA9 QG Qb7 QiK QcG Qad Qtr Ql7 Q7G Qbv.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Definition cut_key_tail:=before_mark Yov YdCt.
Definition cut_key_fields:=before_mark Yov Yete.
Example copy_binding:exists args,binding_before_sites(YuD(strlit "al_keys"))YcVr body=
Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YdCx Y74)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites YcVr cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yy ->lreach cut_key_tail en(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(Ycjn _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcU _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(YfHh en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yav;[discriminate|apply Yav;[discriminate|exact A]]|split]].
+ exists 0;split;[apply Yav;[discriminate|apply YaS]|unfold YaB4;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(Ycjn _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->reached body m(copy_site high)u ->
exists keys k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(Ybn1 _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(Yo8 YaEK body m mid _(w2n h0)tracked_observer_checked(proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YP _ _ _ _ Run Mm)|apply YaS|exact Fit|exact Tail].
Qed.

Definition Ybuy(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark YaPl(YdF false)).
Local Abbreviation sites_aa:=(YaEm prefix_leaf YaPl body_aa).
Example ordinary_copy_sites:filter Ybuy sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[Ybgu;snd Ybgs;panLang.Const(n2w 32)]else
[Yb2b;fst Ybgs;panLang.Const(n2w 20)].
Lemma Yejz {F}(s:state 64 F)keys k high vs dv nv:
Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->YaB4 keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->Ya33 d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold YaB4 in Room;change heapEnd with 33806089704 in Room.
set(base:=Ygh keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,Ygh;rewrite word_mul_n2w;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s Yb2b=Some(ValWord base))by(exact(Yud s _ _ _ _ _ Keys K)).
assert(E:eval s Ybgu=Some(ValWord(base+n2w 20)%w)).
{ unfold Ybgu;cbn[eval extra.OPT_MMAP];unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as <-;cbn[nth_error]in A,N;injection A as <-;injection N as <-.
all: split;[intros d rest x ak[= <- <-] [= <-]Ak;unfold Ya in Keys;rewrite Keys in Ak;injection Ak as <-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->List.In q sites_aa ->YJ q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Ybuy q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Ybuy sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(Yejz u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qcsa.

Module QNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Theorem Yinc {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLL u ->
exists iter ls rv last,reached QG.entry_call start Yd1 iter /\reached Yd1 iter YLL u /\
QJ.entry_call iter(strlit "decode_transaction")decode_args Ypd ls One /\
evaluate(Ypd,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
Yl u=Yl last /\clock u=clock last.
Proof.
intros M Site;destruct(Ye9 _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YoS[seq_second;seq_first]Yd27 _ _ _ _ _ YLL iter cont iteration_dispatch_route(proj1 Mi)Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ypd,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
Yal tx_guard s=true ->reached YeU s Yd1(dec_clock s).
Proof.
intros Active;unfold Yal in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start Ypd u ->
evaluate(Ypd,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yar u ->
evaluate(Yar,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma YgGN init head j:
mapped start ->reached QG.entry_call start(Seq YeU Ygg)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(YakH _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start YeU prior)
by(eapply Yn;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(Yn _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(Yhi0 I Frame start lower Decode Body(dec_clock prior)s M Iter H0 Cut).
apply(Frame prior(dec_clock prior)eq_refl);apply(IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem Yb7M en:
mapped start ->reached QG.entry_call start Yar en ->lower<=clock en ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(Ybja start en M Root)as(u & Site & Called & _).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(YaH _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yinc start u M Site)as(iter & ls & rv & last & At & To & Enter & Run & Fu & Cu).
destruct(Yks _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(Ybi6 start head M Loop)as(init & j & R & Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(YgGN init head j M R Hist T(Seed init R))as Ih.
assert(Rd:reached QG.entry_call start Ypd(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
exact(Frame last en(eq_trans Fen Fu)Iz).
Qed.
End Prefix.
End QNF.

Module QHU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Lemma YeNf {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra(regions:word 64->N->Prop)hp next:
Ycs bs pl rows n bo arr tx log buf extra en ->
YaV last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yo en hp ->Yo last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b /\24<=len /\w2n hp<=w2n b /\w2n b+len<=w2n next)) ->
Ycs bs pl rows n bo arr tx log buf regions last.
Proof.
intros(G & Bounds & ExtraApart)Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in *.
destruct G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold Yo in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaP last bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaP last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:YdC last next owns(old++fresh)).
{ apply(YwA en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+ intros top H b len E;unfold Yo in H;rewrite Stop in H;injection H as <-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+ intros top os fs H B T Gr' item I.
destruct(Ypk last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_ & _ & Above & _)].
* exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
* pose proof(Yc1 en hp item d size(proj1(proj1 Gr item I))Seg).
unfold YS;lia.
Qed.

Lemma YYc {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
Ycs bs pl rows n bo arr tx log buf extra en ->
YaV last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yo en hp ->Yo last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
Ycs bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(YeNf en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old(fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycs bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->YA b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P(G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YaMO input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(Yun en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yazp input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exact(YYc en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros b len a E[L H];destruct(EF b len E)as(A & B).
specialize(Bounds hp(proj1 Dir)b len E);apply Keep;lia.
Qed.

Import Qah QT QiO QhV Qba.
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Lemma YbKV:keeps_key YaD YsQ optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib.
Qed.
End QHU.

Module Qbrk.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example early_sender_exclusion:forallb(YaE YdV6 YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8D {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YdV6 YIr a=true ->YdV6 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yk6r {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YdV6 p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8D Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8D Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8D YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qah.
Theorem Yg37 {F}(start alloc u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YB1 alloc ->
reached YB1 alloc p u ->YbY u Yc3 Yc2 YF.
Proof.
intros M B At Path;destruct(Yk6r start alloc YB1 M B eq_refl At)as(S & P & Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
unfold YbY;rewrite(proj2(Yam _ _ Cs _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_st")YRw YB1=true)Path)),
(proj2(Yam _ _ Cp _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_pad")YRw YB1=true)Path));auto.
Qed.

Theorem Yk6x {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M B Site;destruct(Ye9 _ _ _ _ start u recovery_sender_route(proj1 M)Site)as(s & At & p & z & [= <-] & Edge & _ & <-).
exact(Yg37 start s z sender_body M B At(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
Qed.
End Qbrk.

Module Qdo4.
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
Import QAm Qdw QDR Qh2 QcE QhD Qaa.
Import QaBx Qan Qbl Qa8 QZ Qdr QA2 QtJ.
Definition Yc4L:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition YfOz:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq YbBW(panLang.Return(panLang.Const(n2w 0))).
Definition YgPM:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma YkjD {F} (s t:state 64 F)st pad frontier:
code s=Yi ->YbY s st pad frontier ->
evaluate(Yc4L,s)=(None,t) ->YbY t st pad frontier.
Proof.
intros C(S & P & Bound)E;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
unfold YbY;rewrite(Yao _ _ Cs(Yc4L,s)C eq_refl _ _ E),
(Yao _ _ Cp(Yc4L,s)C eq_refl _ _ E);auto.
Qed.
Import QanS Qc0.
Theorem YkAF {F} (s t:state 64 F)tx cid hp sender st pad frontier ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
YbY s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->
Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall(entry last:state 64 F)value,reached YaJV s Y6i entry ->code entry=Yi ->
Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->
Ya entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 72))) ->
YbY entry st pad frontier ->evaluate(Y6i,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(YaJV,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(YjC9 s t(strlit "pk")72 YlvL hp ret C Hp Hi ltac:(discriminate)eq_refl E)
as(u & last & AtTag & Tail & Cu & Mark & Pk & Mu & Gu & Space & Cap & Names & Gt & Mt & _).
destruct(Ydl YgPM YgPu u last ret(fun a b v R=>YY6 YgPM eq_refl a b _ R)Tail)
as(v & Tag & Calls).
destruct(YDQ(local_arg "pk")_ u v hp(w2n hp)1 Pk ltac:(lia)Tag)as(Lv & Gv & W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame(memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag)Cu).
assert(Lay:YbY v st pad frontier).
{ destruct Layout as(St & Pad & Rest);unfold YbY;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=Yaa hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next))by(rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(YaB Yc4L(Seq YfOz release_return)v last ret eq_refl Calls)as(z & Pub & Suffix).
pose proof(YkjD v z _ _ _ Cv Lay Pub)as Lz.
pose proof(Yhv _ _ _ _ Pub)as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub)Cv)as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(YbI _ _ _ _ _ Pub Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Rcall:reached YaJV s Yc4L v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached YaJV s pc(set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(YkY _ _ _ _ Pub)]]]. }
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:Ya v(strlit "chain_id")cid)by(unfold Ya;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:Ya v(strlit "pk")hp)by(unfold Ya;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs)in A.
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Tv,Iv,(Ybc _ _ _ _ Pv)in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(Y6i,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in * end.
split;[exact(YkjF entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as(Hz & Oz).
destruct(YaB YfOz release_return z last ret eq_refl Suffix)as(y & Address & Final).
pose proof(Yhv _ _ _ _ Address)as La.
assert(Oy:holds frame(memory y)).
{ destruct(YbI _ _ _ _ _ Address Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Pz:Ya z(strlit "pk")hp)by(unfold Ya;rewrite Lpub,Lv;exact Pk).
assert(Outz:Ya z(strlit "out20")sender)by(unfold Ya;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Pz,Outz in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(Yh guestFn_sender_address_from_public_key,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in * end.
refine(Yk6k entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia)Run frame Above _ _ Oz).
- unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K[_ Over];specialize(Below k K);lia. }
destruct(YaB YbBW _ y last ret eq_refl Final)as(end_ & Release & Ret).
assert(My:Ya y(strlit "mark")hp)by(unfold Ya;rewrite La,Lpub,Lv;exact Mark).
destruct(Yc5g y end_ hp(eq_trans(evaluate_code_invariant _ _ _ _ Address)Cz)My Release)as(Ptr & Mem).
destruct(Yly end_ last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qdo4.

Module QbJw.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QDx QDa Qlt Qoa Qaw QQ Qab Qw3 Qff QbY Qa0 Qee QaL QHH QU Qaa.
Definition YdQy {F}(en:state 64 F) (a:word64) :=
forall u,reached Y6i en YaNH u ->
exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp /\w2n a+8<=w2n hp.
Definition YdQA {F}(en:state 64 F) (a:word64) :=
forall u,reached Y6i en Yt1 u ->
exists st pad frontier out n,YbY u st pad frontier /\w2n frontier<=w2n a /\
Ya u(strlit "out")out /\Ya u(strlit "n")n /\w2n a+8<=w2n out /\w2n out+32<=dimword 64.
Definition YdQx {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached Y6i en Y0X u ->evaluate(Y0X,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem YkjH {F}(en z:state 64 F)a rv:
mapped en ->YdQy en a ->YdQA en a ->YdQx en a ->
evaluate(Y6i,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(YkjI en z a rv(proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeYh in Ok;apply existsb_exists in Ok as(nm & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_tx_encode_generic);destruct(Enc _ At)as(hp & fp & sp & Ar & Ord & Low).
destruct(YiVw u t hp fp sp v Mu Ar Ord Body)as(next & _ & _ & _ & Frame);exact(Frame a Low).
- lookup_merge_table_body Look(Yh guestFn_keccak256);destruct(Hash _ At)as(st & pad & frontier & out & n & (St & Pad & Ast & Apad & Bs & Bp) & Low & Out & Len & Disj & Fit).
rewrite <-(n2w_w2n n)in Len.
apply(Yazs u t st pad out(w2n n)v(proj1 Mu)St Pad Out Len(w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia)ltac:(pose proof(w2n_lt a);lia)Fit Body(Yij a(memory u a))).
+ unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
+ reflexivity.
- lookup_merge_table_body Look(Yh guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End QbJw.

Module QcXs.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QDx QDa Qlt Qoa Qaw QQ Qab Qw3 Qff QbY Qa0 Qee QaL QHH QU Qaa.
Import Qdo4 QbJw Qae.
Theorem Yk66 {F}(s t:state 64 F)tx cid hp sender st pad frontier(a:word64)rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
YbY s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->
Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached YaJV s Y6i entry ->
Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->
Ya entry(strlit "out64")(hp+n2w 1)%w ->
YdQy entry a /\YdQA entry a /\YdQx entry a) ->
evaluate(YaJV,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(YkAF s t tx cid hp sender st pad frontier rv(Yij a(memory s a))
(proj1 M)Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc & Hash & Curve).
change(memory last a=memory s a);rewrite(YkjH entry last a v
(path_mapped _ _ _ _ M At)Enc Hash Curve Body);exact Own.
Qed.
End QcXs.

Module QRv.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Definition Ye59:exp 64:=match sender_body with Seq(panLang.Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition YAt:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");Ye59;Var Local(strlit "sender")].
Definition Ya1W:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq YAt Ya1W.
Proof. reflexivity. Qed.
Lemma Yk6y(v c:panSem.v 64) (sender:word64)pc ls sh:
lookup_code Yi(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=YaJV /\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP Yi(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(YaJV,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(Ye4 v(eq_sym V))as[tx ->];destruct(Ye4 c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qc0.
Theorem YkQ3 {F}(s t:state 64 F)sender:
code s=Yi ->Ya s(strlit "sender")sender ->evaluate(YAt,s)=(None,t) ->
exists en last rv tx cid,reached YAt s YaJV en /\
evaluate(YaJV,en)=(Some(panSem.Return rv),last) /\
Ya en(strlit "tx")tx /\Ya en(strlit "chain_id")cid /\Ya en(strlit "out20")sender /\
globals en=globals s /\memory en=memory s /\memory t=memory last /\globals t=globals last.
Proof.
intros C Send E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(R:reached YAt s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");Ye59;Var Local(strlit "sender")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s Ye59)as[c|];[|discriminate];injection Args as <-.
rewrite C in Look;destruct(Yk6y v c sender _ _ _ Look)as(-> & tx & cid & Tx & Id & Out).
exists(set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QRv.

Module Qcsb.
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
Import QT QN QJ QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qlt.
Definition Yev9(p:prog 64):=match p with DecCall k _ f _(DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") && bool_decide(f=strlit "tx_encode_bound") && bool_decide(l=strlit "buf") && bool_decide(g=strlit "alloc")|_=>false end.
Import QcG Qd8 QcI Qdg QRv QAm QbJw QfO ProtectedGlobal Qtm.
Example generic_encoder_outside_writers:forallb(YaE Yev9 Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:YBT YAt=true.
Proof. vm_compute;reflexivity. Qed.



Import Qad Qae.

Theorem YktC {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(YAt,s)=(None,t) ->lower<=clock t ->
Yo s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->
reached YAt s Y6i pk ->YdQy pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(Yn _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start YAt s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Call Here)as At.
pose proof(YwH _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:Y7 u).
{ eapply(YkX Yev9 start u YaNH lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:YjF(Ykk(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yo8 Yev9 YAt s u YaNH(w2n a+8)
generic_encoder_outside_writers(proj1(path_mapped _ _ _ _ Map Recovery))sender_call_floor_check Floor Here eq_refl)
as(next & Ptr & Bound).
destruct Arenas as(cap & fp & sp & Pointers & Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as <-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qcsb.

Module QcE1.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Import Qa0 Qaf QcR Qch Qbrk QRv QbJw QZ Qaa.
Definition Ya0n(p:prog 64):=match p with
|Dec k One(Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition YefY(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:YAm Ya0n Yl2 YefY /\Ya0n Yt1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylhw(vs:list(panSem.v 64))pc ls sh:
lookup_code Yi(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= _ <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(Ye4 n(eq_sym N))as[len ->];destruct(Ye4 out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem Yk6M {F}(s u:state 64 F):
code s=Yi ->reached YAt s Yt1 u ->
exists dst n,Ya u(strlit "out")dst /\Ya u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D & P) & Hit).
destruct(Ygb Ya0n Yl2 YefY D P YAt s u Yt1 C eq_refl eq_refl At Hit)
as(p & v & Seen & _ & [No|(f & args & ls & rt & Fn & _ & (vs & A & Look & _) & ->)]);[discriminate|].
unfold YefY in Fn;apply bool_decide_spec in Fn;subst f;rewrite(YN _ _ C _ _ Seen)in Look.
destruct(Ylhw _ _ _ _ Look)as(n & out & N & O);exists out,n;exact(conj O N).
Qed.
Import Qai.
End QcE1.

Module QaAz.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfu2 {F} mark allow k sh f args b target(s dest:state 64 F):
forallb(YaE mark allow)(functions guestAst)=true ->code s=Yi ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound /\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(YaT mark allow Closed _ _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition YjCc(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem YjCP {F} mark target key size tail(s dest:state 64 F)hp:
forallb(YaE mark YjCc)(functions guestAst)=true ->
mark(Ybux key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=Yi ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
reached(Ybux key size tail)s target dest ->
exists u,reached(Ybux key size tail)s tail u /\reached tail u target dest /\
Ya u key hp /\w2n hp+size<=w2n(Yaa hp(n2w size))<=w2n Yy.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(Yfu2 _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc & ls & rt & val & z & (args & A & L & _) & Run & Edge & Tail).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
destruct(Yfu2 _ _ _ _ _ _ _ _ _ _ Closed(C:code bound=Yi)Off2 eq_refl Hit Tail)
as(pc2 & ls2 & rt2 & v & mid & (vs & Args & Look & _) & Body & Edge2 & After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(w & V & Arg & ->);injection V as <-.
destruct(YdK(set_locals ls2(dec_clock bound))mid(n2w size)v C Arg Body)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End QaAz.

Module QcXt.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Import Qa0 Qaf QcR Qch Qbrk QRv QbJw Qaa.
Import Qam Qfk Qbi Qax Qdw QDR QZ.
Import QcE1 QaAz.
Definition YcY7(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(YaE Ya0n YcY7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcBv:=Yh guestFn_signature_recovery_parameters.
Definition YfoV:=match YdNS with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Ylb7(v c:panSem.v 64)(hp:word64)pc ls rt:
lookup_code Yi(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=YcBv /\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP Yi(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(YcBv,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem Ylcl {F}(en u:state 64 F)hp:
code en=Yi ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
reached Y6i en Yt1 u ->
exists entry,reached Y6i en YcBv entry /\reached YcBv entry Yt1 u /\
Ya entry(strlit "out_hash")hp /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy.
Proof.
intros C Hp Top At.
destruct(YjCP Ya0n Yt1(strlit "h")32 YdNS en u hp
ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s & Seen & Path & H & Fit).
pose proof(YN _ _ C _ _ Seen)as Cs.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]YfoV)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Tick)end.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as <-.
rewrite Cs in Look;destruct(Ylb7 v c hp _ _ _ Look)as(-> & Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(YaT Ya0n YcY7 nonhash_recovery_closed _ _ _ _
(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))
(eq_refl:excludes_site Ya0n YcY7 YfoV=true)Tail)as No;discriminate No.
Qed.
End QcXt.

Module Qdo5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Import Qa0 Qaf QcR Qch Qbrk QRv QbJw.
Import Qam Qfk Qbi Qax Qdw QDR QZ.
Import QaP Qaa Qbz.
Section Trace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a &&framed key a &&trace_local b
|If _ a b=>trace_local a &&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(YaE target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition YdcV p s:=exists q u,stop q=true /\reached p s q u /\reached q u dst last /\FLOOKUP(locals u)key=Some value.
Lemma YlzY p s q u:child_run p s q u ->YdcV q u ->YdcV p s.
Proof. intros Edge(b & t & S & At & To & K);exists b,t;split;[exact S|split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma YlzZ p s:code s=Yi ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->YdcV p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn[trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(YaT _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Tail)];[rewrite Eq in T;congruence|];
apply(YlzY _ _ _ _ Edge);pose proof(Ye5 _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(Y0p _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+ apply IHp1;assumption.
+ apply IHp2;try assumption;erewrite Ybl;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with |- YdcV(if ?cond then _ else _)_=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(YaT _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+ apply IHp;try assumption;change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(Y0p _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition Ylz0 :=YdcV stop key dst last(ValWord w).


Hypothesis Closed:forallb(YaE target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma Yhiu p s:code s=Yi ->trace_local target stop allow key p=true ->
Ya s key w ->reached p s dst last ->Ylz0 p s.
Proof. exact(YlzZ target stop allow key dst last(ValWord w)Closed Hit p s). Qed.
End WordTrace.
End Qdo5.

Module QcXu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Import Qa0 Qaf QcR Qch Qbrk QRv QbJw Qaa.
Import Qam Qfk Qbi Qax Qdw QDR QZ.
Import list.
Lemma YiDN {F}(s:state 64 F)args k(w:word64)vs:
Ya s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as <-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma Yggc(ps:list(varname*shape))(us:list(panSem.v 64))k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t]ps IH];intros[|u us]fm E;try discriminate E.
- change(FLOOKUP(fm |+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us(fm |+ (n,u)));cbn in E;lia.
Qed.
Definition Yc1Q(discard:bool)f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma YeDP {F}(s dest:state 64 F)discard f args key(w:word64)target ps k body rt:
code s=Yi ->Ya s key w ->List.length ps=List.length args ->
FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->
Yc1Q discard f(args++[Var Local key])<>target ->
reached(Yc1Q discard f(args++[Var Local key]))s target dest ->
exists en,reached body en target dest /\Ya en k w /\code en=Yi.
Proof.
intros C K Len Fn Ne Path;destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f(args++[Var Local key])q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls & sh & (vs & Args & Look & _) & ->).
destruct(YiDN s args key w vs K Args)as(us & -> & N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply Yggc;lia|exact C]].
Qed.
End QcXu.

Module Qdo6.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAm QbD.
Import Qa0 Qaf QcR Qch Qbrk QRv QbJw Qaa.
Import Qam Qfk Qbi Qax Qdw QDR QZ.
Import QcE1 QaAz.
Import QcXt Qdo5 QcXu QaP.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition Ylcs:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition YdXo k:=strlit(match k with |Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition Yg7j k:=Yh(match k with |Signpre155=>guestFn_signing_hash_pre155 |Sign155=>guestFn_signing_hash_155 |Sign2930=>guestFn_signing_hash_2930 |Sign1559=>guestFn_signing_hash_1559 |Sign4844=>guestFn_signing_hash_4844 |Sign7702=>guestFn_signing_hash_7702 end).
Definition YhmK k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition YlIb k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition Ylcm k:=Yc1Q true(YdXo k)(YhmK k++[local_arg "out_hash"]).
Definition YgnR(p:prog 64)k:=match p with
|panLang.Call(Some(None,None))f[Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(YdXo k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None))f[Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(YdXo k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition YeL4(p:prog 64):=existsb(YgnR p)Ylcs.
Definition Yg7k:=Yh guestFn_tx_signing_hash_mode.
Definition Ygp2 k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition YjI2:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition YcSp:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition Ylco:=Yc1Q true(strlit "keccak256")(YcSp++[local_arg "out"]).
Definition YeL5(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local Ya0n YeL4 YcY7(strlit "out_hash")YcBv=true /\
trace_local Ya0n YeL5 YcY7(strlit "out")Yg7k=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ylcn p:YeL4 p=true ->exists k,p=Ylcm k.
Proof.
unfold YeL4;intros Found;apply existsb_exists in Found as(k & _ & Found);exists k.
destruct k;unfold YgnR in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma Ylcp p:YeL5 p=true ->p=Ylco.
Proof.
unfold YeL5;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition YjeW(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma YlhA {F}(en u:state 64 F):
code en=Yi ->reached Yt1 en Yt1 u ->u=en.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_ & <-)|(q & t & Edge & Tail)];[reflexivity|].
set(rest:=match Yt1 with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(YaT Ya0n YjeW ltac:(vm_compute;reflexivity)rest _ Yt1 u
(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as No;discriminate No.
Qed.
Theorem Ylcq {F}(en u:state 64 F)hp:code en=Yi ->Ya en(strlit "out_hash")hp ->
reached YcBv en Yt1 u ->Ya u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants & Hash).
destruct(Yhiu _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Ya0n Yt1=true)_ _ C Variants Out At)
as(p & caller & Choice & Site & To & Bound);destruct(Ylcn p Choice)as(k & ->).
pose proof(YN _ _ C _ _ Site)as C1.
destruct(YeDP caller u true(YdXo k)(YhmK k)(strlit "out_hash")hp Yt1
(YlIb k)(strlit "out")(Yg7j k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity)ltac:(discriminate)To)as(wrapper & W & H & Cw).
assert(Route:Yg7j k=Yc1Q false(strlit "tx_signing_hash_mode")(Ygp2 k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(YeDP wrapper u false(strlit "tx_signing_hash_mode")(Ygp2 k)(strlit "out")hp Yt1
YjI2(strlit "out")Yg7k One Cw H eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)W)
as(mode & R & O & Cm).
destruct(Yhiu _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Ya0n Yt1=true)_ _ Cm Hash O R)as(q & call & Mark & Where & Go & V).
apply Ylcp in Mark;subst q.
destruct(YeDP call u true(strlit "keccak256")YcSp(strlit "out")hp Yt1
[(strlit "p",One);(strlit "n",One)](strlit "out")Yt1 One(YN _ _ Cm _ _ Where)V eq_refl
ltac:(vm_compute;reflexivity)ltac:(discriminate)Go)as(entry & E & Dst & Ce).
rewrite(YlhA entry u Ce E);exact Dst.
Qed.
End Qdo6.

Module Qdo7.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbD.
Import Qbrk QcXs QbJw QRv Qai QcL QZ Qaa QAm.
Import Qcsb Qbu Qdb QgF Qah ProtectedGlobal.
Import Qdo6 QcXt QcE1 Qaf QcG Qd8 QcI Qdg Qct Qax.
Definition YgHI(p:prog 64):=match p with DecCall _ _ f[] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(YaE YgHI Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qa0 Qad Qae.

Theorem YjdZ {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start sender_body s ->
Yo s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n YF<=w2n a ->
reached YAt s Y6i pk ->YdQA pk a.
Proof.
intros Map Base Seen Heap(Below & Limit)Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(Yn _ _ _ _ _ _ Public At)as Here.
destruct(Yk6M s u Code Here)as(dst & n & Dst & Len).
assert(Floor:YjF(Ykk(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yo8 YgHI YAt s pk Y6i(w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf & Buf & Gap & Fit).
pose proof(YN _ _ Code _ _ Public)as Cp.
destruct(Ylcl pk u buf Cp Buf Fit At)as(entry & From & To & Out & Size).
pose proof(Ylcq entry u buf(YN _ _ Cp _ _ From)Out To)as Same.
unfold Ya in Dst,Same;rewrite Dst in Same;injection Same as <-.
assert(Layout:YbY u Yc3 Yc2 YF).
{ destruct(Ye9 _ _ _ _ start s recovery_sender_route(proj1 Map)Seen)
as(alloc & Visit & p & ready & [= <-] & Edge & _ & <-).
eapply(Yg37 start alloc u Yt1 Map Base Visit);eapply Yn;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists Yc3,Yc2,YF,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(Yaa dst(n2w 32)));lia.
Qed.
End Qdo7.

Module Qayo.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Theorem Yc3I {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F)low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(YaE alloc_mark Qct.writer_family)(functions guestAst)=true ->
YBT root=true ->size<dimword 64 ->code start=Yi ->
reached QG.entry_call start root initial ->YjF(Ykk low)initial ->reached root initial goal last ->
exists b,Ya last key b /\low<=w2n b /\w2n b+size<=w2n Yy.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(YasZ _ _ _ _ _ _ _ _ U Safe C Begin At)as(s & Seen & q & u & D & E & Tail).
change(Some tail=Some q)in D;injection D as <-.
pose proof(YN _ _ C _ _ Begin)as Ci;pose proof(YN _ _ Ci _ _ Seen)as Cs.
destruct(Yo8 alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b & Hp & Low & High).
destruct(YoS _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc & ls & rt & val & t & (vs & Args & Look & _) & Run & En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
rewrite Cs in Look;destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(w & V & Arg & ->);injection V as <-.
destruct(YdK(set_locals ls(dec_clock s))t(n2w size)val Cs Arg Run)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold Ya;rewrite(YcgZ _ _ _ _ _ _ _(proj2 U)Slot(Ye5 _ _ _ _ Cs E)Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qayo.

Module QaDq.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition Ybiq(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition YkaK(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition YeRQ(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition YkaN(k:point_use):=match k with normalize_sum=>Yh guestFn_ec_mul2|_=>Y0X end.
Definition YcvN k:=match find_binding(Ybiq k)(YkaN k)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yc1U k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_)|DecCall _ _ f(Var Local x::_)_=>bool_decide(f=YeRQ k /\x=Ybiq k)|_=>false end.
Definition YeRN k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=Ybiq k)|_=>false end.
Definition YcvP k:=List.hd[](lexical_paths(Yc1U k)(YcvN k)).
Definition YaJo k:=lexical_at(YcvP k)(YcvN k).
Example point_use_routes k:
unique_route(binding_tail::YcvP k)(Yc1U k)(DecCall(Ybiq k)One(strlit "alloc")[Const(n2w 96)](YcvN k))(YaJo k) /\
route_root_checks(binding_tail::YcvP k)(Yc1U k)YAt=true /\
branch_slot_route(Ybiq k)(YcvP k)(YcvN k)=true /\
forallb(YaE(YeRN k)Qct.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Yktf {F} k(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s(YaJo k)u ->exists b,Ya u(Ybiq k)b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(Yc3I YAt(YcvP k)(Yc1U k)(YeRN k)(Ybiq k)
96(YcvN k)(YaJo k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End QaDq.

Module QaCF.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaDq.
Import list.
Lemma YjoT(names:list varname)(args:list(panSem.v 64))tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab |++ ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros[|v vs]tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab |+ (x,v)) |++ ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma Ydv7 {F}(s:state 64 F)f arg rest k(b:word64)ps sh body rt pc ls r:
code s=Yi ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP Yi f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->
Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D(vs & A & L & _);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate].
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(_ & ->);unfold Ya.
change(FLOOKUP((FEMPTY |+ (k,ValWord b)) |++ ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite YjoT by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition Yc1T wide:=if wide:bool then Yh guestFn_ec_mul2 else Yh guestFn_ec_to_affine.
Definition YgDJ wide:=strlit(if wide:bool then "out" else "pt").
Definition YdMq wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition YkaI wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f[Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _(Op asm.Add[Var Local n;Const w]))(DecCall d _ g _(Seq _(DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64 /\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition Yb6s wide(p:prog 64):=YkaI wide p.
Definition Ychx wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=YdMq wide)|_=>false end.
Example point_body_origins wide:
forallb(YqF(Yb6s wide)(fun f=>bool_decide(f=YdMq wide)))(functions guestAst)=true /\
forallb(YaE(YhI(Yb6s wide)(fun _=>false))(fun _=>true))(functions guestAst)=true /\
YeS(Ychx wide)YAt=(if wide then[YaJo multiply_out]else[YaJo normalize_sum;YaJo normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma YfTY {F} k(s:state 64 F)args ls rt b:
code s=Yi ->Ya s(Ybiq k)b ->YJ(YaJo k)(YeRQ k)args ->
QJ.entry_call s(YeRQ k)args(Yc1T(match k with multiply_out=>true|_=>false end))ls rt ->
Ya(set_locals ls(dec_clock s))(YkaK k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_ <-].
- eapply(Ydv7 s(strlit "ec_mul2")(Var Local(strlit "pq"))_ _ _ multiparameters One(Yh guestFn_ec_mul2)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Ydv7 s(strlit "ec_to_affine")(Var Local(strlit "pq"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Ydv7 s(strlit "ec_to_affine")(Var Local(strlit "sum"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem YgDI {F}wide(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s(Yc1T wide)u ->
exists b,Ya u(YgDJ wide)b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(Ygb(Yb6s wide)(fun _=>false)(fun f=>bool_decide(f=YdMq wide))D Parents YAt s u(Yc1T wide)Cs
ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Ychx wide p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[Ychx];apply bool_decide_spec;reflexivity. }
pose proof(Yc9 _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(YaJo ?k)_=>
destruct(Yktf k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(YfTY k st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End QaCF.

Module QaBC.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Definition YbdG:=match find_binding(strlit "okr")Y0X with Some b=>b|None=>Skip end.
Definition Ydq2(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition YeSa(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition Ydq4(p:prog 64):=match p with Dec k _(Var Local x)_=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition Ydq3(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]Ydq2(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]YbdG)YbdG /\
forallb(YaE YeSa Qct.writer_family)(functions guestAst)=true /\
forallb(YqF Ydq4 Ydq3)(functions guestAst)=true /\
forallb(YaE(YhI Ydq4(fun _=>false))(fun _=>true))(functions guestAst)=true /\
YeS Ydq2 YAt=[YbdG].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ydq1(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>Ydq3 f|_=>false end.
Example all_decompress_callers:YeS Ydq1 YAt=[YbdG].
Proof. vm_compute;reflexivity. Qed.
Lemma YfM5 {F}(s:state 64 F)args ls rt b:
code s=Yi ->Ya s(strlit "pr")b ->YJ YbdG(strlit "secp256k1_decompress_r")args ->
QJ.entry_call s(strlit "secp256k1_decompress_r")args(Yh guestFn_secp256k1_decompress_r)ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call(vs & Args & Look & _).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_ <-];cbn[OPT_MMAP eval]in Args;unfold Ya in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yh guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Y8x _ _ _ _ D _ _ _ _ Look)as(_ & ->);reflexivity.
Qed.
Theorem Yksb {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s(Yh guestFn_secp256k1_decompress_r)u ->
exists b,Ya u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(Ygb Ydq4(fun _=>false)Ydq3 Decl Parents YAt s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Ydq1 p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(Yc9 _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(Yc3I YAt[]Ydq2 YeSa(strlit "pr")96 YbdG YbdG
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(YfM5 st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
End QaBC.

Module QaD9.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QEa QDJ QDa QbJw QRv QDx QAm QZ QdF Qfo.
Import QaBC QaCF Qla Qaxq QaC4 QcG QcI Qdg Qcsb Qct Qax.
Example multiplication_entry_observed:forallb(YaE(Yb6s true)Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QaD9.

Module QaCG.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx Qla.
Inductive emission_link:=Y2e|public_curve|emit_x|emit_y.
Definition Yjs7 k:=match k with Y2e=>YaJV|public_curve=>Y6i|_=>Y0X end.
Definition Yb2E k:=match k with Y2e=>match find_binding(strlit "pk")YaJV with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>Yjs7 k end.
Definition source_slot k:=strlit(match k with Y2e=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition YaH9 k:=strlit(match k with Y2e=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition YbgG k(p:prog 64):=match k,p with
|Y2e,panLang.Call _ f[Var Local tx;Var Local cid;_]=>bool_decide(f=YaH9 k /\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f[_;_;_;_;Var Local o]_=>bool_decide(f=YaH9 k /\o=strlit "out64")
|emit_x,panLang.Call _ f[Var Local x;_]|emit_y,panLang.Call _ f[Var Local x;_]=>bool_decide(f=YaH9 k /\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition Yb2D k:=List.hd[](lexical_paths(YbgG k)(Yb2E k)).
Definition YbtZ k:=lexical_at(Yb2D k)(Yb2E k).
Definition Yj9L(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::Yb2D Y2e)(YbgG Y2e)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](Yb2E Y2e))(YbtZ Y2e) /\
route_root_checks(binding_tail::Yb2D Y2e)(YbgG Y2e)YAt=true /\
branch_slot_route(strlit "pk")(Yb2D Y2e)(Yb2E Y2e)=true /\
forallb(YaE Yj9L Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(Yb2D k)(YbgG k)(Yb2E k)(YbtZ k) /\
route_root_checks(Yb2D k)(YbgG k)YAt=true /\branch_slot_route(source_slot k)(Yb2D k)(Yb2E k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YjmR {F}(start s t:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s(YbtZ Y2e)t ->exists b,Ya t(strlit "pk")b /\low<=w2n b /\w2n b+72<=w2n Yy.
Proof.
intros C R H P;destruct key_buffer_routes as(U & S & K & Cl).
exact(Yc3I YAt _ _ _(strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity)eq_refl C R H P).
Qed.
Theorem YgiJ {F} k(start s t:state 64 F):code start=Yi ->
reached QG.entry_call start YAt s ->reached YAt s(YbtZ k)t ->
exists en,reached YAt s(Yb2E k)en /\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U & Safe & Slot).
destruct(YasZ _ _ _ _ _ _ _ _ U Safe C R P)as(en & From & Way);exists en;split;[exact From|].
exact(YcgZ _ _ _ _ _ _ _ U Slot(YN _ _(YN _ _ C _ _ R)_ _ From)Way).
Qed.
End QaCG.

Module QaC5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QG QT QN QU Qx7 QcXu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Lemma YiDM {F}(s:state 64 F)args e(w:word64)vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as <-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma Yj6r {F}(s:state 64 F)f args e(b:word64)ps k body rt pc ls sh:
code s=Yi ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->
Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D(vs & A & Look & _);destruct(YiDM s args e b vs V A)as(us & -> & N).
rewrite C in Look;destruct(Y8x _ _ _ _ D _ _ _ _ Look)as(_ & ->);apply Yggc;lia.
Qed.
End QaC5.

Module QaC6.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Definition YeFv k:=match YbtZ k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[]end.
Definition YeFu k:=List.removelast(YeFv k).
Definition YeFx k:=match k with Y2e=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with Y2e|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(YeFx k))]|_=>Var Local(source_slot k)end.
Definition YgiM k(b:word64):=match k with Y2e|emit_y=>(b+n2w(YeFx k))%w|_=>b end.
Definition YcWd k:=match k with Y2e=>Y6i|public_curve=>Y0X|_=>YauE end.
Definition YgiH k:=strlit(match k with Y2e=>"out64"|_=>"out" end).
Definition YeTh k:=let word4:=Comb[One;One;One;One]in match k with Y2e=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
YeFv k=YeFu k++[link_value k] /\List.length(YeTh k)=List.length(YeFu k) /\
FLOOKUP Yi(YaH9 k)=Some(YeTh k++[(YgiH k,One)],(YcWd k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma Ycnh {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(source_slot k)b ->
YJ(YbtZ k)(YaH9 k)args ->QJ.entry_call s(YaH9 k)args(YcWd k)ls rt ->
Ya(set_locals ls(dec_clock s))(YgiH k)(YgiM k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A & L & Fn).
assert(Args:YeFv k=args)by(destruct k;exact(proj2 Call)).
rewrite <-Args,A in Ent;refine(Yj6r s(YaH9 k)(YeFu k)(link_value k)_(YeTh k)_ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value YgiM YeFx eval OPT_MMAP];unfold Ya in H;rewrite H;reflexivity.
Qed.
End QaC6.

Module QaDr.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC6 Qla.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition YbrH stage:=match stage with public_stage=>Y2e|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition Ydaw stage:=match stage with emitter_stage=>Y0X|_=>YAt end.
Definition YdYV stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[YbrH stage]end.
Definition Yhae stage(p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f[] (DecCall k _ g _(DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _(Seq _(DecCall d _ g[_;panLang.RStruct(Const w::_)]_))=>bool_decide(w=n2w 13822214165235122497 /\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _(DecCall k _ f[RField i(Var Local x)]_)_)_=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3 /\x=strlit "a")
|_,_=>false end.
Definition Yhad stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition YeBQ stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=YaH9(YbrH stage))&&negb(existsb(fun k=>YbgG k p)(YdYV stage))
|_=>false end.
Example stage_origins stage:let entry:=Yhae stage in let name:=YaH9(YbrH stage)in
forallb(YqF entry(fun f=>bool_decide(f=name)))(functions guestAst)=true /\
forallb(YaE(YhI entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(YaE(YeBQ stage)(Yhad stage))(functions guestAst)=true /\
excludes_site(YeBQ stage)(Yhad stage)(Ydaw stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:YeS(YbgG k)QG.entry_call=[YbtZ k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem YdO5 {F} stage(start r u:state 64 F):
code start=Yi ->reached QG.entry_call start(Ydaw stage)r ->
reached(Ydaw stage)r(YcWd(YbrH stage))u ->
exists k t args ls rt,List.In k(YdYV stage) /\reached(Ydaw stage)r(YbtZ k)t /\
YJ(YbtZ k)(YaH9 k)args /\QJ.entry_call t(YaH9 k)args(YcWd k)ls rt /\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(YN _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D & Parents & Closed & Safe).
destruct(Ygb(Yhae stage)(fun _=>false)(fun f=>bool_decide(f=YaH9(YbrH stage)))D Parents
(Ydaw stage)r u(YcWd(YbrH stage))Cr ltac:(destruct stage;reflexivity)ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p & t & At & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(YaT _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>YbgG k p)(YdYV stage)=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[YeBQ]in Good;
assert(E:bool_decide(YaH9(YbrH stage)=YaH9(YbrH stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k & K & Tag).
pose proof(Yc9 _ _ _ _ _ C(Yn _ _ _ _ _ _ Root At)Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[YdYV YbrH]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End QaDr.

Module QaDN.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr QZ.
Definition YcJV {F}(s:state 64 F)key low size:=exists b,Ya s key b /\low<=w2n b /\w2n b+size<=w2n Yy.
Lemma YkAp {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s Y6i u ->YcJV u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(YdO5 public_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(YjmR start s st low C Root Floor Site)as(b & Hb & Lo & Hi).
pose proof(Ycnh Y2e st args ls rt b(YN _ _(YN _ _ C _ _ Root)_ _ Site)Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
Lemma YkAo {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s Y0X u ->YcJV u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(YdO5 curve_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(YgiJ public_curve start s st C Root Site)as(pk & P & Same).
destruct(YkAp start s pk low C Root Floor P)as(b & Hb & Lo & Hi).
assert(H:Ya st(source_slot public_curve)b)by(unfold Ya;rewrite Same;exact Hb).
exists b;split;[exact(Ycnh public_curve st args ls rt b(YN _ _(YN _ _ C _ _ Root)_ _ Site)H Call Ent)|auto].
Qed.
Theorem YizK {F}(start s en u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YAt s ->YjF(Ykk low)s ->
reached YAt s Y0X en ->reached Y0X en YauE u ->YcJV u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(Yn _ _ _ _ _ _ Root Curve)as Full.
destruct(YdO5 emitter_stage start en u C Full At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
pose proof(Yn _ _ _ _ _ _ Curve Site)as Caller;destruct(YgiJ k start s st C Root Caller)as(orig & O & Same).
destruct K as[<-|[<-|[]]];destruct(YkAo start s orig low C Root Floor O)as(b & Hb & Lo & Hi).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(Ycnh emit_x st args ls rt b(YN _ _(YN _ _ C _ _ Full)_ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(Ycnh emit_y st args ls rt b(YN _ _(YN _ _ C _ _ Full)_ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End QaDN.

Module Qdo8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT QU QaCF QDa QaBC Qdq Qaxq QcI Qdg QaD9 QQ QdF QaC4 Qd8 Qab QbJw Qaf QJ QEa QaDN QAm Qla Qaa QDJ QRv Qcsb QG QcG Qad Qtm Qae.

Open Scope N_scope.

Theorem YkAv {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached QG.entry_call start sender_body s ->
Yo s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yg3=Some(ValWord ws)) ->
reached YAt s Y6i pk ->YdQx pk a.
Proof.
intros Map Seen Heap(Below & Limit)Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start YAt s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(YN _ _(proj1 Map)_ _ Call)as Code.
assert(Floor:YjF(Ykk(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(Yn _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s Y0X en).
{ rewrite sender_call_layout;eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(Yn _ _ _ _ _ _ Seen From)as Full.
apply(YfLR en t a rv(path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YgMe start v z ws a res Map
(Yn _ _ _ _ _ _ Full Site)(Stable _ _(Yn _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt Yy)as Fit.
split;[|split;[|split]];intros e E.
+ destruct(Yksb start s e(w2n a+8)(proj1 Map)Call Floor
(Yn _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ pose proof(Yn _ _ _ _ _ _ Curve E)as Path.
destruct(YgDI true start s e(w2n a+8)(proj1 Map)Call Floor Path)
as(dst & Out & Low & High).
destruct(Yo8(Yb6s true)YAt s e mul2(w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap & Ptr & Gap & Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+ destruct(YgDI false start s e(w2n a+8)(proj1 Map)Call Floor
(Yn _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ destruct(YizK start s en e(w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qdo8.

Module Q3a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU Qdq Qan Qdo7 QbY QQ Qab Qai QbJw QJ QAm Qdo8 Qaa Qbrk QRv Qcsb QcXs QG Qad Qtm Qae.

Open Scope N_scope.

Theorem Yc6z {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(YAt,s)=(None,t) ->lower<=clock t ->
Ya s(strlit "sender")sender ->Yo s hp ->
w2n sender+20<=w2n hp<=w2n Yy ->
w2n YF<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yg3=Some(ValWord ws)) ->
Yo t hp /\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap(Room & Limit)Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(YkQ3 s t sender(proj1 Ms)Sender Run)
as(en & last & rv & tx & cid & At & Body & Tx & Id & Out & EnterG & EnterM & ExitM & ExitG).
pose proof(Yk6x start s Map Base Seen)as Layout.
assert(EnLayout:YbY en Yc3 Yc2 YF).
{ unfold YbY in *;rewrite EnterG;exact Layout. }
assert(EnHeap:Yo en hp)by(unfold Yo;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n Yy)by lia.
assert(Regions:forall pk,reached YaJV en Y6i pk ->
YdQy pk a /\YdQA pk a /\YdQx pk a).
{ intros pk Visit.
pose proof(Yn _ _ _ _ _ _ At Visit)as Public.
split.
+ exact(YktC start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap(proj1 Older)Limit Public).
+ split.
* exact(YjdZ start s pk hp a Map Base Seen Heap Older Above Public).
* exact(YkAv start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(Yk66 en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast & Cell).
split.
- unfold Yo;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Q3a.

Module Q4Z.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QU Qdq QaU Qba QcM Qbk QQ Qab Qc8 Qaf QJ QD9 Qaa QN QG Qtm.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry Yd6 Yc4M YLF)(functions guestAst)=true /\
Ye0 Yd6 Yc4M YLF QG.entry_call=true /\
Ye0 Yd6 Yc4M YLF sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yga6 input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs /\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yg3=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed & Scan & Target).
destruct(Yft _ _ _ Closed _ _ _ _ Code Scan Target At)as(q & st & Marker & Visit & Tail).
pose proof(Yc9 Yd6 _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yb1f input ctxt s0 k st D Visit)as(bs & ws & Block & Workspace & Floor).
pose proof(YN _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(Yam _ _ workspace_table_checked Yec st p v Ct
eq_refl(Yn _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Q4Z.

Module Q3r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import Qsw QlH Qa4.
Lemma Ye4K {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaV en bs pl rows n bo arr tx log builder ->
YcF en hp directory segments records zones ->
Yla en hp bs pl rows n bo arr tx log builder segments records zones ->
Yp3 en bs pl rows n bo arr tx log builder buf segments records zones ->
Yvr directory records zones floor ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
YcF last top directory segments records zones /\
Yla last top bs pl rows n bo arr tx log builder segments records zones /\
Yp3 last bs pl rows n bo arr tx log builder buf segments records zones /\
forall b len,Yea en hp directory segments records zones b len ->
forall a,YA b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0 & _ & _ & H & _ & _ & BsTx & TxEnd & _).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,Yea en hp directory segments records zones b len ->
forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a[Lo Hi].
pose proof(Yun en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(YmL en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(YoN en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _(or_intror(or_intror(or_introl eq_refl))))Pieces).
- split.
+ refine(proj1(YaF6 en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap(Y0Z _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
* split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
* split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
* intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Seg]. }
unfold YS in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YA in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
+ split.
* exact(Yc8Z en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group(proj1 Dir)Top A Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))
Dom Byte Keep(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ix).
* exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaV en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group(h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions)Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(Ye4K en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D & S & I & _).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj(N.le_trans _ _ _ Bound(proj1 Span))Regions))))).
Qed.

Lemma YhOl {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaV en bs pl rows n bo arr tx log builder ->
YfN en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
YfN last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(Ye4K en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(Yacm en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr en last h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yc1 en h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia.
Qed.
End Q3r.

Module Q3U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN Qiq Qf9 QcL Qaw Qai QG QJ QQ Qaf Qax Qwa QbG Qjv QcB Qad Qae.
Open Scope N_scope.
Local Opaque Yi.
Import Qtm.
Definition Ye56(p:prog 64):=match p with
|DecCall k One f[Const w]_=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(YaE Ye56 YlE)(functions guestAst)=true /\
forallb(YaE Ye56 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yc8N {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YB1 alloc ->
lower<=clock alloc ->Yo alloc hp ->aligned 3 hp /\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C & I).
assert(A:Y7 alloc).
{ refine(YkX Ye56 start alloc YB1 lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold Yo in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.
End Q3U.

Module QQL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT.
Definition Ymy(extra:word 64->N->Prop) (key:word 64)b len :=
extra b len \/(b=key /\ len=24).
Lemma YaFl extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(Ymy extra key)key.
Proof.
intros Al Fit;split;[lia|intros a(j & J & ->);exists key,24;split;[right;auto|]].
unfold YA;rewrite(Ynn key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YAt=true /\
globals_check(Yae false)(preserves_key(Yae false)24)YAt=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)YAt=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)YAt=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->evaluate(YAt,s)=(None,t) ->lower<=clock t ->
reached QG.entry_call start YB1 alloc ->
Yo alloc key ->Yo s hp ->Ya s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yy ->
memory s=memory alloc ->globals s=globals alloc |+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n YF<=w2n bs ->
Ycs bs pl rows n bo arr tx log buf extra alloc ->
query_owned(Ymy extra key)key /\
Ycs bs pl rows n bo arr tx log buf(Ymy extra key)t /\
w2n bs+80<=w2n key /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space & Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group & _).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsTx & TxKey & Bs & Ts & _).
unfold Yo in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(Yga6 input ctxt s0 k s D At)as(bs' & ws & Name & Low & Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yo t hp /\memory t a=memory alloc a).
{ intros a L E;destruct(Yc6z start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End & W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];
first[rewrite(globals_check_sound _ _(Ybw _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybw _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybw _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybw _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yab5 alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead
ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))). }
split;[exact(YaFl extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(YeNf alloc t bs pl rows n bo arr tx log buf extra(Ymy extra key)key hp
Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YF)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End QQL.

Module Q4E.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QaM Qci Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import QarF.
Import QOi Qkr.
Import QOq.
Import QaJb Qn0 Qbu Qa8 QqT QcR Qch Qfs QbbZ QbG QbD QAc Qax.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Import QbXq QlL Qoa.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma YaKN a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma YhJ8 k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh /\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma YjDb a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b /\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Q4E.

Module Qadi.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Qadi.

Module QalD.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QOq QbD.
Import QaJb QPQ QAG Qbk QaU Qdb QaGr Qbz Qadi.
Definition Yf9H high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(YaE YNC Yxc)(functions guestAst)=true /\
checked_binding_spine YNC Yxc Yar=true /\
incoming_slot YNC(strlit "index")Yar=true /\
forall high,incoming_slot(YaXY(Yf9H high))(strlit "index")YbZ=true.
Proof. repeat split;try(vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma Yc3Q {F} high(s u:state 64 F):
code s=Yi ->reached YbZ s(Store(YOx high)(YTE high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=Yf9H high).
assert(K:Ybif k(Store(YOx high)(YTE high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin & Closed & Check & _).
destruct(YbNr _ _ _ _ _ Origin C At K)as(p & x & Parent & Edge & Seen).
pose proof(YSE _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(YbsG _ _ _ _ _ _ Way(proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn[YaXY]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End QalD.

Module Q0f.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QFT Ql7.
Example receipt_allocation_unique_check:
forallb(YaE YbNj YWg)(functions guestAst)=true /\
YeS(fun p=>negb(separated YbNj YWg p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YbAD {F}(start s t:state 64 F):
code start=Yi ->reached QG.entry_call start Yth s ->reached QG.entry_call start Yth t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed & Static).
exact(YaeN _ _ Closed QG.entry_call start Yth s t C Static eq_refl A B).
Qed.
End Q0f.

Module Q5O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qbz.
Import Qat Qad QalD QPQ QAG QaJb Qdb Qao Qadi QaGr QaU Qbk Ql7 QaF4 QAc QOi Qa8 QjH QbH Qbd Qaa.
Import extra.
Import QbXq QbG Q0f QqT Qoa QOu Q3K.
Definition YfTu(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then[seq_second]else[]).
Definition YfTt(high:bool):=if high then Seq(YXn true)YsE else Y7e.
Example encoded_parent_checks:forall high,
Ypz(YeqG high)(YfTt high) /\
unique_route(YfTu high)(path_mark[seq_first](YeqG high))Yar(YfTt high) /\
slot_route(strlit "index")(YfTu high)Yar=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem Yeoe {F} high(start u pub:state 64 F)count:
mapped start ->reached QG.entry_call start Yth pub ->Ya pub(strlit "ntx")count ->
reached QG.entry_call start(YXn high)u ->
exists j,Ya u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent & Route & Slot).
assert(On:YeqG high(YXn high)=true)by(destruct high;reflexivity).
destruct(Yks _ _ _ _ _ Parent(proj1 M)At On)as(x & Seen & Edge).
destruct(Ye9 _ _ _ _ start x Route(proj1 M)Seen)as(en & Entry & Path).
pose proof(Yre _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(Yc3U start en M Entry)as(init & head & j & ls & rv & last & Visit & Past & Guard & Id & Cap & Rest).
destruct(YdoN start init M Visit)as(pub2 & Pub2 & _ & Same).
pose proof(YbAD start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold Ya;rewrite Keep;exact Id|].
apply(YceQ start init head j count M Visit Past);[unfold Ya;rewrite Same;exact Count|exact Guard].
Qed.
End Q5O.

Module Q5o.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QaM Qci Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import QarF.
Import QOi Qkr.
Import QOq.
Import QaJb Qn0 Qbu Qa8 QqT QcR Qch Qfs QbbZ QbG QbD QAc Qax.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Import QbXq QlL.
Import Q4E Q5O Qaw QbyY QOu Quu QEu Qcqw Qaa Qoa Q3K.
Lemma YdiN {F}(m enc:state 64 F):
evaluate(YbkT,m)=(None,enc) ->memory enc=memory m /\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold YbkT in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as <-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Q5o.

Module QOe.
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
Import QaM.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma YiMs p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn[first_before];rewrite H;reflexivity. Qed.
Theorem Yzh {F} target(last:state 64 F)p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s /\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn[first_before];intro Found.
- rewrite(YiMs target H)in Found;destruct(early target)eqn:Hit.
+ injection Found as <-;eexists;split;apply at_mark;assumption.
+ discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(mid & Left & Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import QJ.
Lemma YQm {F} mark target(u s:state 64 F)key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u(DecCall key sh f args tail)s ->
exists pc ls rt val z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound /\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QOe.

Module QbXr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz.
Import QEu Qe3 Qfd Qa9 Qcb Qbn.
Lemma Yjbe {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->YrC s bs ->w2n(YE bs)<=w2n dst ->YdGY s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start & End & Records)Bound log buf items Group Rows q In b len Seg[Lo Hi].
destruct(YaJQ s bs(YE bs)(block_rows++[YaC])(Yaa bs(n2w 80))
ltac:(lia)YbbP Records)as(initial & Bind & Ordered).
assert(Eq:items=initial).
{ apply(Yt9 s hp(YE bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(Y8k s _ _ _ item Ordered Member)as(stop & _ & Max & Ready).
exact(Yawl s stop _ item Ready Max). }
subst items;destruct(Y8k s _ _ _ q Ordered In)as(stop & _ & Max & Ready).
destruct(Yc1 s stop q b len Ready Seg);lia.
Qed.
End QbXr.

Module QgA.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qy2 QEu Qcb Qa9 Qbx Qbb Qbn Qmu Qfd QbXr Qaz QbD QZ.
Import Parameters.
Definition Yc5(bo req:word 64):=w2n req+128-w2n bo.
Definition YOL owns(bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo /\bytes=Yc5 bo req).
Definition YaoF(bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,YV q b bytes ->
YS bo(Yc5 bo req)b bytes.
Lemma Yesl {F}(s:state 64 F)hp owns items bo req:
YdC s hp owns items ->YaoF bo req items ->
YdC s hp(YOL owns bo req)items.
Proof.
intros(G & Peers)Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R & Apart);split;[exact R|].
intros base len b n[Old|[-> ->]]Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import QaO QI9 QlC.
Lemma YjT7 {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req /\w2n req+128<=w2n lo) ->
YaoF bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(Y8k s hi items lo q Ordered In)as(stop & Min & Max & Ready).
destruct(Yc1 s stop q b len Ready Seg).
unfold YS,Yc5;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma Yh6t bo req old fresh:
YaoF bo req old ->YaoF bo req fresh ->
YaoF bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End QgA.

Module QPk.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QCf QgA Qcb.
Definition YGb {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
YaoF bo arr(old++fresh).



Import QEu Qd2.
End QPk.

Module Q5P.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
YGb s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
YGb t bs pl rows n bo arr tx log builder /\
forall extra,Ycs bs pl rows n bo arr tx log buf extra s ->Ycs bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:Yo t hp)by(unfold Yo;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Gr':YdC t hp owns(old++fresh)).
{ apply(YwA s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a I Seg[Lo End];pose proof(Sep r I b len Seg).
unfold YS,Yc5 in *;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(YaP t bs)(block_rows++[YaC])os ->
List.Forall2(YaP t tx)tx_rows fs ->YdC t top owns(os++fs) ->old=os /\fresh=fs).
{ intros top os fs B T G;exact(Ypk t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:YaV t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra(_ & Size & Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold Yo in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh(proj1 Dir)Bl Tr Gr). }
exists hp,parts,records,zones;split.
+ refine(YoN s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_).
intros b len Piece a[Lo End];pose proof(Yun s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);apply Keep;lia.
+ split.
* destruct Snap as(os & fs & B & T & G & OldSep).
destruct(Ypk s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
* split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold Yo in H;rewrite Top in H;injection H as <-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte _).
intros b len a Seg[Lo End];pose proof(Ytb s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Q5P.

Module Q6r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7e st ->
caller_path mark YB1 alloc Y7e st ->
reached QG.entry_call start Yth pub ->Ya pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yj st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
YGb st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YaV st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,Ycs bs pl rows n bo arr tx log buf extra st ->Ycs bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Y7e with(Seq(YXn false)(Seq(YXn true)YsE))in Path.
destruct(YaKN _ _ _ _ _ _ Path eq_refl)as(mid & First & Rest).
destruct(YaKN _ _ _ _ _ _ Rest eq_refl)as(v & Second & Tail).
assert(Root:reached QG.entry_call start(YXn false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeoe false start st pub count M Pub Count Root)as(j & Index & J).
destruct(proj2(Yc3L start st M B At))as(bytes & len & Enc).
assert(L:w2n(Yom txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(Yzr txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(Yom txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(Yzr txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Yom txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(Yeof st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached QG.entry_call start YsE v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(Yn _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y4V _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ AtA),<-(Qbg.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Q6r.

Module Q6s.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Local Abbreviation body:=(YdF false).
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Definition YbJF:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)YbJF=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start body m ->
lower<=clock m ->caller_path mark YB1 alloc body m ->
exists st,caller_path mark YB1 alloc Y7e st /\
reached QG.entry_call start Y7e st /\
mapped st /\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,Yo m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
YaV st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor /\
forall extra,Ycs bs pl rows n bo arr tx log buf extra m ->Ycs bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbkT Yam0)in Path.
destruct(YaKN _ _ _ _ _ _ Path eq_refl)as(enc & Index & Tail).
change Yam0 with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]Y7e)in Tail.
destruct(YQm mark YB1 alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Y7e eq_refl Tail)as(pc & ls & rt & v & last & Enter & Run & Edge & Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YP _ _ _ _ Index Mm)as Me.
destruct Enter as(vs & Args & Look & Tick);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key YbJF ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbD key _(Ybw key 24)encoder(All key In)
(set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(YdiN m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YP _ _ _ _ Run Me)|split;[apply Names;cbn[YbJF List.In];tauto|]].

intros hp Hp.
destruct(YdJi start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold Yo in Hp;rewrite Hp in H;injection H as <-.
destruct(YdiN m enc Index)as(Mem & Gl).
assert(Ae:YaL enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold YaL;rewrite !Gl by discriminate;auto. }
destruct(Yhr2(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Index)as(Di & _ & Bi & _).
pose proof Ord as(_ & Limit & _ & _ & _ & Al & _).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)
Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[YbJF List.In]in *;tauto))as(Gt & Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(YYc m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Q6s.

Module QatM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qdj Qcs QaD6 QcEr Qcn.
Theorem Ycgj input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n YF<=w2n ws /\ w2n ws+8<=w2n bs /\
exists nib,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(YcUf input ctxt s0 k sys lower D Sys Cut U P)
as(first & hp & owner & lo & hi & base & row & Site & _ & _ & Layout & Order).
pose proof(YfZ start b first(evaluate_decls_functions _ guestAst s0 D)B Site)as <-.
destruct Layout as(_ & _ & Front & Earlier & _ & W & Registered & G & _).
rewrite Ws in W;injection W as <-. rewrite Bs in G;injection G as <-.
destruct Registered as(_ & _ & _ & Scratch & _).
split;[lia|split;[exact(proj1 Order)|]].
destruct(YeAx input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & hp0 & ws0 & bs0 & bo & item & Site0 & Path & H & Limit & Bs0 & Older & Work & Cache & Rest).
destruct Work as(_ & _ & _ & nib & Nib & _).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End QatM.

Module QchK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import QZ Qa2T QaKv Qa6E.
Theorem YdAJ input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists hdr si pl arr n,
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\w2n YF<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n /\QaKv.Yajp h arr n pl /\
w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr /\Yw9 start hdr(pl+n2w 32)%w /\w2n YF<=w2n si /\Yw9 start hdr si /\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & Reach & Route).
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YeAX input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Ranges]) & Witness).
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(YaBw st h pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|split].
+ apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+ split;[unfold QaKv.Yajp;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
* right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
* split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia|exact Order]].
Qed.
End QchK.

Module QcXv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO.
Import QgQ Qgo.
Import QfV Qai QPi QgL QbWm QbCg Qbty QbWC Qb16 Qb8C QcgC QbWD Qfs Qe7 QaW QL0 QaM.
Import Qf6 QeF QbaK QcgG QbWJ Qa33 Qih QcqL.
Import Qbv2 QaKv Qfr.
Theorem YkQa input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->Yajp en arr n pl ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
Yajp fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=YpN arr j)by(unfold YpN,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor & O).
assert(Ord:Yw9 start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(YaKo input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V(conj P(eq_ind_r(fun a=>memory en a=Word len)L Len))ltac:(lia)ltac:(lia)Ord Prior Saved Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End QcXv.

Module Qb2I.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A QbI6 Qb8B QaML QboW Qay1 Qnk QaDh QatJ.
Import Qa1N Qb18 QaKv Qa2T QaVV QeY.
Theorem YcBh input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec u ->
exists si pl bs,Ya u(strlit "si")si /\memory u si=Word pl /\Ya u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\YaG(w2n bs)(globals u) /\YJI u pl bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Yg5F input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YcBf z u _ Mz Fz Rz)as(bs & Block & Before).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(YeAX input ctxt s0 k u D Path)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & lo' & ws' & other & _ & H & A & _).
rewrite Block in H;injection H as <-;exact A.
- apply(YWY b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl & rows & cnt & P & C & B & G & Top & [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import QeY Qaa Qfl QaZ QaVV Qa2T.
Theorem YdyW input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Ya h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YaG(w2n bs)(globals h) /\YJI h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & At & Path).
destruct(YcBh input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(YaBw st h payload arr n(YN _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_ & Mem & G & _ & _ & Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(YWY st h payload bs bs Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb2I.

Module Qb2J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO.
Import QgQ Qgo.
Import QfV Qai QPi QgL QbWm QbCg Qbty QbWC Qb16 Qb8C QcgC QbWD Qfs Qe7 QaW QL0 QaM.
Import Qf6 QeF QbaK QcgG QbWJ Qa33 Qih QcqL.
Import Qbv2 QaKv Qfr.
Import Qcm.
Import extra.
Import QchK QcXv QaKv.
Local Lemma YdyQ {F}(s:state 64 F)f body params sh pc rt p:
code s=Yi ->FLOOKUP Yi f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
Ya(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;reflexivity|discriminate]. Qed.
Import Qb2I QeY Qah.
Theorem YkN8 input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yyk h ->
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YfU bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si /\Ya en(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\YaG(w2n hdr)(globals fin) /\YJI fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start YfU en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdAJ input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:Ya en(strlit "si")si)by(exact(YdyQ h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(YdyW input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yao _ _(proj1 QeY.block_pointer_after_init)(YfU,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YaKo input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- split;[eapply Ybx3;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply Yq;pose proof(w2n_lt hdr);lia).
destruct(YaKo input ctxt s0 k _ fin hdr si pl arr n ret lower(pl+n2w 32)%w arr(n2w n)D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Arr(eq_ind_r(fun a=>memory h a=Word(n2w n))Count Off))ltac:(lia)ltac:(lia)PlOrder Prior Saved Run Time)as(P & L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(YkQa input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qb2J.

Module QbGh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO.
Import QgQ Qgo.
Import QfV Qai QPi QgL QbWm QbCg Qbty QbWC Qb16 Qb8C QcgC QbWD Qfs Qe7 QaW QL0 QaM.
Import Qf6 QeF QbaK QcgG QbWJ Qa33 Qih QcqL.
Import Qbv2 QaKv Qfr.
Import Qcm.
Import extra.
Import QchK QcXv QaKv.
Import Qb2J QfP QaKw QaZ Qbz.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]Y7R Yyk Yqq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QeY Qah.
Theorem YdAH input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start Yqq site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\YaG(w2n hdr)(globals site) /\YJI site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(YoS[seq_second]Y7R _ _ _ _ _ Yqq h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(YkN8 input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End QbGh.

Module QbjE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qba Qmv Qaa ProtectedGlobal Qan QfP QaKw Qgz QcF Qai Qw7 QaN Qb8G.
Import Qaj Qau QbGh QaKv.
Import QeY Qah.
Theorem Yjeh input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start YtF t ->
Y7 t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\YaG(w2n hdr)(globals t) /\YJI t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad _ _ _ D)as Base.
destruct(Ye9 _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached Yqq s YtF t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YdAH input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(Yb0l start s lower M Base Prior Saved At ltac:(pose proof(YaH _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(Yb0m start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(Yre _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(YoS[seq_second;binding_tail;seq_second;seq_second]YapI _ _ _ _ _ YtF s b U(proj1 Ms)Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ms)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YP _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:YbY b Yc3 Yc2 YF).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S |rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa hp(n2w 32))in *;change(w2n hp+32<=w2n next)in Fit.
destruct(YbHI b u(loc "hdr")(loc "bh")next fp sp Yc3 Yc2 YF hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu & Su & W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YapI Ybps YtF)by(exact(proj2(proj2 U))).
pose proof(YP _ _ _ _ Hash Mb)as Mu.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_ & Prefix & Mg).
assert(Same:Yx t=Yx u)by(rewrite <-Mg;exact(Yf6 _ Ybmr _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yqq _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(YWY s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QbjE.

Module Qb2K.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import QaVV Qaf Qa2T QbCp Qih Qa1N Qfl QeY QbGh QfP QaKw Qfz.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->
reached QG.entry_call start goal t ->Ya t(strlit "si")si ->
exists b,reached QG.entry_call start base b /\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(Ye9 _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite <- (Yre _ _ _ _ _ _ _ U Frame(YN _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YcEU input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ s ->Ya s(strlit "si")si ->Yho start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_ & _ & _ & _ & _ & Loc).
destruct(YbsZ input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
End Qb2K.

Module Qdo9.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import QeY Qah.
Theorem Yjeg input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start YnQ s ->
Y7 s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\YaG(w2n hdr)(globals s) /\YJI s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached YtF b YnQ s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(Yjeh input ctxt s0 k b lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(Yre _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(YoS[seq_second;seq_second;seq_second] (Ylj "validate_header")_ _ _ _ _ YnQ b c U(proj1 Mb)Bound)as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:Ya7r entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycdw entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in * end.
assert(Mc:mapped c)by(exact(YP _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylj "validate_header")YbAT YnQ)by(exact(proj2 U)).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last & Prefix & Mg).
assert(Same:Yx s=Yx mid)by(rewrite <-Mg;exact(Yf6 no_reads YgZ _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)YtF _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(YWY b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qdo9.

Module QdZ.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import QaVV Qaf Qa2T QbCp Qih Qa1N Qfl QeY QbGh QfP QaKw Qfz.
Import Qb2K Qcn Qdj QhV Qcs.
Definition Ya9 {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem Yd3Q input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ s ->Ya s(strlit "si")si ->w2n si+96<=w2n pl ->Ya9 start pl.
Proof.
intros D start Root S Gap.
pose proof(YcEU input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1(proj2 count_validation_path))C Root)as(v & V & _).
destruct(Ye9 _ _ _ _ _ _(proj1 allocated_hash_route)C V)as(a & A & _).
destruct(Ye9 _ _ _ _ _ _ header_hash_binding_route C A)as(h & H & _).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st & At & _).
destruct(Y3A input ctxt s0 k st D At)as(hp & ws & bs & item & _ & _ & _ & _ & _ & (_ & _ & (digits & Hp & _) & _) & _ & Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End QdZ.

Module QcE2.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import QbCp Qih Qa1N Qfl QbGh QfP Qfz.
Import Qaf Qc0 Qb2K Qdo9 Qg8 QbCq QbCo QgN QiM Qau QaKw Qdq.
Import QdZ QeY Qah.
Theorem YjcQ input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yo0 out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya out(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\YaG(w2n hdr)(globals out) /\YJI out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached YnQ s Yo0 t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(Yjeg input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ Next);lia)Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(Ya7M start s YnQ M(Yad _ _ _ D) (YGk _ _ D)eq_refl Visit)as(ws & HpW & W).
pose proof(YcEU input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M(Yad _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YK1,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbI _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
pose proof(YaSw start en ws M At W)as Writes.
destruct(Ybke en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)YnQ _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(Yd3Q input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(YWY s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QcE2.

Module QcE3.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH Qaw.
Import QdK QmZ Qhp.
Import QcJ QbJd Qb8K.
Import Qfd Qaz.
Import QcE2 QaKv.
Import QdZ QeY Qah.
Theorem YjcT input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yzu t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya t(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\YaG(w2n hdr)(globals t) /\YJI t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Site & Path).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct(YjcQ input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ At);lia)Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M(Yad _ _ _ D)Prior Saved Site ltac:(pose proof(YaH _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(YaMq s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yo0 _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+ apply(YWY s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QcE3.

Module Qa9u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF Ql7.
Import QaS QaN QaOx Qgq QcE3 QaKv QaZ Qai Qan Qaj Qau Qaa QaW Qba.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start Yjd en ->
exists u,reached QG.entry_call start YoP u /\
clock en<=clock u /\globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(Ygb Ycmo Yl2 YbYH Decl Parents QG.entry_call start en Yjd
(proj1 M)eq_refl eq_refl Site eq_refl)as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT Yb49(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YdIy p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[apply(YaH _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.

Import QdZ QeY Qah.
Theorem YdAB input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock en ->
reached QG.entry_call start Yjd en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya en(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\YaG(w2n hdr)(globals en) /\YJI en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(Ye9 _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YjcT input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(YWY c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qa9u.

Module Qbzf.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qbd Qa9u QaGT QaF Qgv QaYA.
Import QdZ QeY Qah.
Theorem YeAP input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yaq out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\w2n YF<=w2n pl /\Ya out(strlit "pl")pl /\Ya out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr /\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\YaG(w2n hdr)(globals out) /\YJI out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path)C Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached Yjd en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YdAB input ctxt s0 k en lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ Path);lia)Entry)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
pose proof Rows as(_ & arr & n & A & Count & Bound & More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV en(strlit "si")0 w V)as(p & P & W);unfold Ya in P;rewrite Si in P;injection P as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV _(strlit "pl")40 w V)as(p & P & W);unfold Ya in P;cbn[locals set_var set_locals]in P;rewrite FLOOKUP_UPDATE in P;injection P as <-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as <- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qbzf.

Module QcXw.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qbd Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Definition Yh4u:=path_mark[binding_tail;seq_second]YbCm.
Example cleared_output_route:unique_route[seq_second;seq_second]Yh4u Yaq YrY.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QdZ QeY Qah.
Theorem Ygax input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->
reached QG.entry_call start YrY last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\w2n YF<=w2n pl /\Ya last(strlit "pl")pl /\Ya last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\YaG(w2n bo+88)(globals last) /\YJI last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ cleared_output_route(proj1 M)Root)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & _ & <-).
assert(Path:reached Yaq s YrY b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(YaH _ _ _ _ Path);lia).
destruct(YeAP input ctxt s0 k s lower D Prior Saved Time Begin)as(pl & hdr & arr & n & Block & Nibble & PlLow & Pl & Ntx & Arr & Count & Bound & (old & Ptr & Low & High) & Rows).
assert(A:Y7 s).
{ refine(YkX Yid start s Yaq lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M(Yad _ _ _ D)Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo & fp & sp & P & O);rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtI,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(YpV,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(YP _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(Ybpg a b bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yaa bo(n2w 88)));lia)Clear)).
destruct(Ya5g s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' & _ & Keep).
assert(Loc:locals b=locals a)by(destruct(YbI _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yaq _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Pl';exact Pl|split;[unfold Ya;rewrite Loc,(Yam5 _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+ exists(Yaa bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+ apply(YWY s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QcXw.

Module QcXx.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Definition Yfx4:=spine_route(Ylj "bal_init")YrY.
Example reflected_builder_route:unique_route Yfx4(Ylj "bal_init")YrY Yw4.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YcmH ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds(Ylj "bal_init")p Yw4 ->
follows_route ds p s Yw4 t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaG(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaG(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma YiIz ds q off value:q<>Store(Yfl(strlit "bo")off)value ->off<88 ->YcmH ds q ->
YcmH(seq_second::ds)(Seq(Store(Yfl(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U(b & a & [= <-] & E & Path)M Bo Floor Below Held.
assert(W:evaluate(Store(Yfl(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(Ybi _ _ _ _ W)as(_ & G).
apply(IH F a t bo frame(proj2 U)Path(YP _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below).
apply(YaHi frame bo(memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(Ysh s a(Yfl(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydy _ _ _ _ Bo));[rewrite Yq;destruct Floor as(h & _ & Hi & _);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma YfW0 ds q key sh args k:YcmH ds q ->
YcmH(binding_tail::ds)(DecCall key sh(YNN k)args q).
Proof.
intros IH F s t bo frame U(b & a & [= <-] & E & Path)M Bo Floor Below Held.
destruct(YoS ds(Ylj "bal_init")_ _ _ _ _ Yw4 _ _ U(proj1 M)E)as(pc & ls & rt & rv & mid & Call & Run & ->).
destruct(YaFL k _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor ltac:(intros x H;specialize(Below x H);lia)Held Run)as(Floor' & Held').
pose proof(YcgA k _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(YP _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem YfxZ:YcmH Yfx4 YrY.
Proof.
assert(Stop:YcmH[]Yw4)by(intros F s t bo frame _(_ & <-)_ B G _ H;auto).
repeat first[exact Stop|apply YiIz;[discriminate|vm_compute;reflexivity|]|apply(YfW0 _ _ _ _ _ BlockAllocate)|apply(YfW0 _ _ _ _ _ BlockList)].
Qed.
End QcXx.

Module QET.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QcXw QcXx QbH QOd Qb2 Qe9.
Import QgF QdZ QeY Qah.
Theorem Ygav input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yw4 t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\w2n YF<=w2n pl /\Ya t(strlit "pl")pl /\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\YaG(w2n bo+88)(globals t) /\YJI t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ygax input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia)Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
destruct(YfxZ _ s t bo(Yb66(w2n hdr)(memory s))U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia)ltac:(intros addr H;reflexivity))as(Bt & Fl & Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)YrY _ _ _(proj1 Ms)eq_refl(Yd3 _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite(Yre _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path);exact Pl|split].
- unfold Ya;rewrite(Yre _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr -> memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(YWY s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]YLb Yw4 YaW.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YqQ input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start YaW site ->
exists pl hdr(bo:word 64)n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\w2n YF<=w2n pl /\Ya site(strlit "pl")pl /\Ya site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n hdr+88<=dimword 64 /\YJI site pl hdr /\YTn site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ first_beacon_builder_route(proj1 M)Root)as(s & Visit & q & b & [= <-] & E & q2 & u & [= <-] & Sk & _ & <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Path:reached Yw4 s YaW b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(YaH _ _ _ _ Path);lia).
destruct(Ygav input ctxt s0 k s lower D Prior Saved Time Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Yap4 start s lower M(Yad _ _ _ D)Prior Saved Visit Time)as A.
assert(Run:evaluate(YP3,s)=(None,b))by(inversion E;subst;assumption).
destruct(YaZp s b(w2n bo+88)Ms A Cap Run)as(Builder & lo & End & Pl' & _ & Keep).
assert(Loc:locals b=locals s)by(destruct(YbI _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yw4 _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(Yam _ _(proj1 block_output_name_checked)Yw4 _ _ _(proj1 Ms)eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp & _ & Floor & _);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(YWY s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QET.

Module Qcsc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QdT Qhl QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import QQh QwR QfB.
Import QaJ QaL.
Definition YbLm {F}(s t:state 64 F)key(bo:word 64)limit:=
(forall j w,key<>j ->Ya s j w ->Ya t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma YfW3 {F} k key args pc ls sh(s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->YnG s bo limit fields ->off+8<=88 ->
QJ.entry_call s(YNN k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(Yfl(strlit "bo")off)(Var Local key),st)=(None,t) ->
YbLm s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo & Fit & Floor & Fields).
destruct(YaFL k s fin args pc ls sh(ValWord value)limit
(Yb66 limit(memory s))M Entry Floor ltac:(auto)ltac:(intros a W;reflexivity)Run)as(_ & Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(YcgA k _ _ _ _ _ _ _(proj1 M)Entry Run)by auto;exact Bo. }
destruct(YbE st t _(Var Local key)_ value(Ydy _ _ _ _ G)
ltac:(apply YaS)Store)as(_ & _ & Other).
split.
- intros j w Ne H;unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store)).
apply(Yav _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qcsc.

Module Qb9s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QdT Qhl QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import Qcsc.
Lemma YeNO {F} key args off q(s sys:state 64 F)bo limit fields(size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(Yash key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YnG s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
YnG t bo(w2n base+w2n bytes)((off,base)::fields) /\ YbLm s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(Yc0m BlockAllocate key args(Yash key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(Yc0p BlockAllocate s fin args pc ls sh(ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>YfW3 BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs & Args & Look & _);destruct(Desc vs Args)as(bytes & Size & ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YNN BlockAllocate)with(strlit "alloc")in Look;
rewrite Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en fin bytes(ValWord value)(proj1 M)eq_refl Run)
as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
destruct L as(_ & Base & (p & Ptr & L & Max) & _);change(Yo s value)in H;
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:YnG st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(Yaa value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yaa value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(Yalp st sys(Store(Yfl(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t & RunStore & More & Visit).
destruct(Ycud st t bo _ fields off(Var Local key)value Ls ltac:(apply YaS)ltac:(lia)Apart RunStore)
as((B & Fit & Floor & Old) & New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v[Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma YdJC {F} key args off q(s sys:state 64 F)bo limit fields(size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(Yash key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YnG s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
YnG t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(YeNO key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t & base & bytes & A & B & Sz & Low & Fields & _).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem YgOL {F}(s sys:state 64 F)bo:
mapped s ->YnG s bo(w2n bo+88)[(64,n2w 0)] ->reached YrY s sysbody sys ->
exists pub t rcs req count,reached YrY s Yth pub /\reached Yth pub sysbody sys /\Ya pub(strlit "ntx")count /\
reached YrY s YaiC t /\reached YaiC t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(YFE count)<=w2n req /\
YnG t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(Ybvr BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)
ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[YaGj]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n /\bytes=YFE n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(YaUe pub vs Args)as(n & Ntx & ->);exists(YFE n);eauto. }
destruct(YdJC(strlit "rcs")[YaGj]32 _ pub sys bo _[(64,n2w 0)]_
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(Ybvr BlockList(strlit "logs")_ 40 Ya2l b sys bo _[(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(YdJC(strlit "reqs")req_args 56 YaiC c sys bo _[(32,rcs);(64,n2w 0)]_
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(Yn _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qb9s.

Module QcE4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import Qb9s Qa36 QbhF Qhl QdT QZ Qai QaN.
Theorem YjdM input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists pub t bo rcs req count,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")count /\
reached QG.entry_call start YaiC t /\reached YaiC t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
YnG t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(YcUh input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(F0:YnG s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YgOL s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
pose proof(YcUk input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(YaH _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YFE count)=w2n count*16+16).
{ unfold YFE,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(Yn _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End QcE4.

Module QbXs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import Qb9s Qa36 QbhF Qhl QdT QZ Qai QaN.
Import QcE4 Qb2 Qhu Qdm Qlz.
Lemma YgTm {F}(s sys:state 64 F)bo limit fields:
mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->YnG s bo limit fields ->reached YaiC s sysbody sys ->
exists t,reached YaiC s Yw4 t /\reached Yw4 t sysbody sys /\YnG t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4).
destruct(Ybvr BlockList(strlit "rls")_ 72 tail s sys bo _ fields M eq_refl ltac:(lia)ltac:(intros j x I;specialize(Older j x I);lia)L R)as(u & _ & A & Rest & Lu & _).
destruct(Yalp u sys(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4 ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply Yn;[exact A|exact Visit]|split;[exact Next|]].
apply(YdJG u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x I;specialize(Older j x I);lia)StoreRun).
Qed.
Theorem YhIj input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists pub b bo rcs req count,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")count /\
reached QG.entry_call start YaW b /\reached YaW b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
YnG b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(YjdM input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(pub & t & bo & rcs & req & count & Pub & Count & T & Rest & Space & EndSize & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgTm t sys bo(w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)
ltac:(intros off v[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Fields Rest)as(b & B & Next & Fb).
pose proof(Yn _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOz _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End QbXs.

Module QcXy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QdT Qhl QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import QQh QwR QfB Qb9s.
Import Qcsc QaJ.
Lemma Ygxa {F} key off q(s sys:state 64 F)bo limit fields:
let cmd:=DecCall key One(strlit "lst_new")Ya2s(Yash key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YnG s bo limit fields ->
reached cmd s sysbody sys ->
exists t l data,reached cmd s q t /\reached q t sysbody sys /\limit<=w2n l /\w2n l+24<=w2n data /\
YnG t bo(w2n data+128)((off,l)::fields) /\YfF t l data 0 16 /\ YbLm s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(Yc0m BlockList key Ya2s(Yash key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(Yc0p BlockList s fin Ya2s pc ls sh(ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>YfW3 BlockList key Ya2s pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(YedB s pc ls sh(proj1 M)Ent)as(-> & State);rewrite State in Run.
destruct L as(_ & Base & (l & Ptr & Low & Max) & _).
destruct(YaV0(YbsU s)fin l(ValWord value)(proj1 M)Ptr Max Run)
as(esz & cap & Esz & Cap & Next & Room & Eq & Head & Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-;injection Eq as ->.
set(data:=Yaa l(n2w 24))in *;set(top:=Yaa data(n2w 128))in *.
change(Yo fin top)in Next;change(w2n data+128<=w2n top<=w2n Yy)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in *.
assert(Ls:YnG st bo(w2n data+128)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(Yalp st sys(Store(Yfl(strlit "bo")off)(Var Local key))q
ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(t & Write & More & Visit).
destruct(Ycud st t bo _ fields off(Var Local key)l Ls ltac:(apply YaS)ltac:(lia)Apart Write)as((B & Fit & Floor & Old) & New).
destruct(YbE st t _(Var Local key)_ l(Ydy _ _ _ _(proj1 Ls))ltac:(apply YaS)Write)as(_ & _ & Preserve).
exists t,l,data;split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v[Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->Yj t l i=Yj fin l i).
{ intros i I;unfold Yj;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data & Count & Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.

Definition YjXG :=
Seq(Store(Yfl(strlit "bo")80) (Var Local(strlit "ntx")))Yw4.




Lemma YbMF {F}(s t:state 64 F)key bo limit l data count cap:
YbLm s t key bo limit ->
w2n bo+88<=w2n l -> w2n l+24<=limit -> limit<dimword 64 ->
YfF s l data count cap -> YfF t l data count cap.
Proof.
intros(_ & Keep)Lo Hi Fit(D & N & C).
assert(E:forall i,i+8<=24 ->Yj t l i=Yj s l i).
{ intros i I;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.

Theorem Yfwm {F}(s sys:state 64 F)bo:
mapped s ->YnG s bo(w2n bo+88)[(64,n2w 0)] ->reached YrY s sysbody sys ->
exists pub t rcs req count logs logdata stable data,
reached YrY s Yth pub /\ reached Yth pub sysbody sys /\Ya pub(strlit "ntx")count /\
reached YrY s Yw4 t /\reached Yw4 t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(YFE count)<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
YnG t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
YfF t logs logdata 0 16 /\ YfF t stable data 0 16 /\
Yaj t bo 80 count.
Proof.
intros M L Path.
destruct(Ybvr BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)
ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[YaGj]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n /\bytes=YFE n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(YaUe pub vs Args)as(n & Ntx & ->);exists(YFE n);eauto. }
destruct(YeNO(strlit "rcs")[YaGj]32 _ pub sys bo _[(64,n2w 0)]_
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb & F1).
pose proof(Yn _ _ _ _ _ _ A B)as AB.

destruct(Ygxa(strlit "logs")40 Ya2l b sys bo _[(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)
ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & logs & logdata & C & Cr & Logs & Logdata & Lc & Vc & F2).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(YeNO(strlit "reqs")req_args 56 YaiC c sys bo _
[(40,logs);(32,rcs);(64,n2w 0)]_(path_mapped _ _ _ _ M AC)ltac:(lia)
ltac:(intros j x[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(u & req & bytes & U & Ur & -> & Req & Lu & F3).
pose proof(Yn _ _ _ _ _ _ AC U)as AU.
destruct(Ygxa(strlit "rls")72 YjXG u sys bo _
[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)
ltac:(intros j x[E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)
as(v & stable & data & V & Vr & Stable & Data & Lv & Sv & F4).
pose proof(Yn _ _ _ _ _ _ AU V)as AV.
destruct(Yalp v sys(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))
Yw4 ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M AV)Vr)
as(t & Write & More & Visit).
change(w2n req+128<=w2n stable)in Stable.
change(YbLm u v(strlit "rls")bo(w2n req+128))in F4.
assert(Nv:Ya v(strlit "ntx")n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(Ycud v t bo _[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]
80(Var Local(strlit "ntx"))n Lv Nv ltac:(lia)
ltac:(intros j x[E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia)Write)as(Lt & CountSlot).
destruct(YbE v t _(Var Local(strlit "ntx"))_ n(Ydy _ _ _ _(proj1 Lv))Nv Write)as(_ & _ & Cells).
assert(F5:YbLm v t(strlit "ntx")bo(w2n data+128)).
{ split;[intros j w _ H;unfold Ya;rewrite(proj1(Ybi _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp & H & Low & High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(Yn _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata
(conj Req(conj Stable(conj Data(conj Lt(conj _(conj _ CountSlot))))))))))).
- apply(YbMF _ _ _ _ _ _ _ _ _ F5);try lia.
apply(YbMF _ _ _ _ _ _ _ _ _ F4);try lia.
apply(YbMF _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(YbMF _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End QcXy.

Module Qb9t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import Qb9s Qa36 QbhF Qhl QdT QZ Qai QaN.
Import QcE4 Qb2 Qhu Qdm Qlz.
Import QcXy Qcsc QfB Qe9.
Theorem Yjcj input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists b bo rcs req count logs logdata stable data,
reached QG.entry_call start YaW b /\reached YaW b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
YnG b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
YTn b(w2n data+128) /\YfF b logs logdata 0 16 /\ YfF b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(YcUh input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(F0:YnG s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Yfwm s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
pose proof(YcUk input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(YaH _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YFE count)=w2n count*16+16).
{ unfold YFE,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(Yn _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)U P Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as Arena.
assert(AllFields:YnG b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x[E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOz _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(YaZp _ _(w2n data+128)Mb Arena(proj1(proj2(proj2 Fb)))H)
as(Installed & edge & Floor & _ & _ & Keep)end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a,_ ->memory ?fin a=_ =>
assert(Frame:YbLm b fin(strlit "ntx")bo(w2n data+128))
by(split;[intros j w Ne H;unfold Ya;rewrite(Yhv _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia])end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply YbMF;[exact Frame|lia|lia|lia|exact Lw].
- eapply YbMF;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qb9t.

Module Q1t.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr QbU.
Import QaB QjH QkM QeK Qay Qe7 Qbw Qaa Qax Qfo.
Definition YaY3 f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(YaE YaCt YaY3)(functions guestAst)=true /\
excludes_site YaCt YaY3 YIj=true /\YoO YIj=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdWP {F}(s t:state 64 F)r frame:
code s=Yi ->evaluate(YIj,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed & No & Shape).
refine(YgH YIj s a C _(YIj,s)(reached_root _ _)Shape r t Run).
split;intros;exfalso;match goal with H:reached YIj s ?q ?st |- _=>pose proof(YaT _ _ Closed YIj s q st C No H)as Bad;discriminate Bad end.
Qed.
End Q1t.

Module QYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL.
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Import Qyb.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->YdX root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YiQ2:YeM leaf allow p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(Ych0 root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj(YP _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End QYR.

Module QqG.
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
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import Qcu.
Theorem YWE {F} p(s t:state 64 F)low r:
code s=Yi ->YjK[]p=true ->YhO p=true ->
excludes_site YlV Yl9 p=true ->YaG low(globals s) ->
evaluate(p,s)=(r,t) ->Y5D r ->YaG low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 p s low 0).
{ apply(YaMc p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY p s lower(Ykk low)C(Y1P p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YaX7 p s 0(Ykk low)C(Y1P p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Resume(N.le_0_l _)Init).
Qed.
End QqG.

Module Qbzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Theorem YlUP {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys(Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yhc;cbn[List.In];tauto.
destruct(YhW7 s t bs pl rows n bo arr hp top low H Top(proj1 Span)D B ltac:(lia)ltac:(lia)ltac:(lia)
Keep ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite Keep;[exact Value| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* apply(YaNI t hp top bs tab _);[|exact(proj1 Span)].
apply(Ydj0 s t hp bs tab _ Read ltac:(key_eq Names)D B);intros a Lo Hi;apply Keep;lia.
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(YoN s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(Yun s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address base len Piece)as Begin.
pose proof(YmL s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
apply Keep;lia.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qbzg.

Module Q1G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Local Abbreviation body:=(Yh guestFn_lst_new).
Definition YdD8 f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with").
Example list_catalog_checks:YjK[]body=true /\YhO body=true /\
excludes_site YlV Yl9 body=true /\
forallb(fun k=>forallb(Qah.entry_ok k YdD8)(functions guestAst) &&
keeps_key k YdD8 body)Yhc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q1G.

Module QVK.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbu QJ Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem Yz9 {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\Yl t=Yl u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t & Tail & Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t & Tail & Mem);destruct H0 as(vs & Args & Look & Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End QVK.

Module QWT.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import Qkr.
Import Qak QcJ QaY Qh2 QiC Qiz.
Import QPw Qah QaJb.
Import QSo QOq QwR Qti Q1G QiK QvY Qb7 QOi QaJ QZ QbN Qdv Qc2.
Import Qaoy QVK QjN Qafr Qol QOl Qwk QeK Qbu QcN.
Definition stable_push:=match find_binding(strlit "rl")YbZ with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark YcbA YbZ.
End QWT.

Module QXY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.
Local Abbreviation body:=(Yh guestFn_encode_receipt).
Definition YdtD f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:YjK[]body=true /\YhO body=true /\
excludes_site YlV Yl9 body=true /\
forallb(fun k=>forallb(Qah.entry_ok k YdtD)(functions guestAst) &&
keeps_key k YdtD body)Yhc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Import QjH Qbv.
End QXY.

Module QVp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.

Import QWT QXY QAG QCv QjH Qbv QOi QPw.
Import QcN Qd1 Qjr.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Definition Ybjq(after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))YaY6.
End QVp.

Module QbNU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.
Import Qwk QXY QLu Qa8 QCv Qdv Qbt QeK QbJ QaB.
Import QVp.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).




End Pipeline.
End QbNU.

Module QbCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.

Import QWT QXY QAG QCv QjH Qbv QOi QPw.
Import QcN Qd1 Qjr.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QVp QEu Qkb Qbu QAG QaJb QWT QOq.
Import QbNU Qabg QPQ Qb8W Qti QMN QOl.
Definition YgOD f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma YkyH {F}(s t:state 64 F)f args b ls rt r:
code s=Yi ->YgOD f ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(YgOJ(set_locals ls(dec_clock s))t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed & Roots).
assert(In:List.In f YeXB)by(destruct Name as[->|[->| ->]];cbn[YeXB List.map List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yeh _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(Yciz _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).






End Writers.
End QbCQ.

Module QbCR.
Import Qak Qb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbr QaJb.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.

Import QWT QXY QAG QCv QjH Qbv QOi QPw.
Import QcN Qd1 Qjr.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QVp QEu Qkb Qbu QAG QaJb QWT QOq.
Import QbNU Qabg QPQ Qb8W Qti QMN QOl.
Import QwL QfB QbCQ.


Definition YhmQ {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,Yo s hp /\w2n hp<=w2n Yy /\16*cap<dimword 64 /\count<=cap /\
YfF s l data count cap /\forall c,cells c ->
(forall off,List.In off[0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).



Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).




End Pipeline.
End QbCR.

Module Qb2L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Theorem YhWl {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:
Yo s hp ->YbO s bo arr pl rows n bs cell ->
w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->
w2n dst+8<=w2n arr+128 ->YdGY s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_ & _ & Idx & _).
pose proof Idx as(h & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold Yo in Old;rewrite Hp in Old;injection Old as <-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite Yq in Pl by lia;lia.
- destruct Off as[->| ->];rewrite Yq in Bo by lia;lia.
- unfold YA in Inside;lia.
- destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Miss j k its Gr Rw q In b len Seg Inside).
+ assert(q=r)by(apply(Ya6 s hp hp q r(YaO s hp q R)
(YaO s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(Ytb s hp r Ready b len Seg);unfold YA in Inside;lia.
+ destruct(Ybg s bs _ items YaC Rows ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:Yay s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:Yv peer=tab).
{ destruct Cell as(_ & A);change(Yj s bs 72=Word(Yv peer))in A;congruence. }
assert(E:YlX tab arrays=peer)by(apply(Ya6 s hp hp _ _
(YaO s hp _ R)(YaO s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(Yun s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory)))))Address b len Piece);unfold YA in Inside;lia.
Qed.

Import QbCR QfB.
Lemma YkqF {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:
Yo s hp -> w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->
YfF s l data count cap -> w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->
w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->YbO s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->YdGY s hp bs pl rows n bo arr dst) ->
YhmQ s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_ & _ & Pl & _) & _).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(YhWl s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia.
Qed.
End Qb2L.

Module QZ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn QatM QET QaN QZ QvY QdZ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbXr QbXs QEu QFT Ql7 QdT Qfd Qe3.
Definition Yahg {F}(start first:state 64 F)bs pl rows n bo arr:=
exists pub rcs count,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")count /\
Yj first bo 32=Word rcs /\w2n bs+80<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr /\
forall hp dst,w2n bo<=w2n dst ->YdGY first hp bs pl rows n bo arr dst.
Theorem Yawg input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
Yl first=Yl b ->YbO first bo arr pl rows n bs ws ->
Yahg start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhIj input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & rcs & req & count & Pub & Count & B' & _ & Space & End & Fields).
assert(b'=b)by(exact(YfZ start b' b(proj1 M)B' At));subst b'.
pose proof C as((Bs & _ & _ & RL & RE & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
destruct Fields as(Bo' & _ & _ & F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as <-.
assert(Ceq:forall off,Yj first out off=Yj b out off)by(intro off;exact(f_equal(fun x=>Yj x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(F1 56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Ceq,Req in Arr;injection Arr as <-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_ & _ & Rc).
destruct(YajB input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out0 & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(YfZ start b0 b(proj1 M)B0 At));subst b0.
destruct W as(_ & Owner & _);rewrite Blookup,Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(Yl f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as <-.
assert(I:YrC first owner)by(change(YrC(Yl first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(Yjbe first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End QZ3.

Module Qcsd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QaO Qak Qae Qad Qbs.
Import Qbd.
Import Qhr Ql7 QA4 QFT.
Import Qb9s Qa36 QbhF Qhl QdT QZ Qai QaN.
Import Qbc7 QbXs.
Lemma YiSP {F}(pub sys:state 64 F)bo txs lim:
mapped pub ->YnG pub bo lim[(24,txs)] ->reached Yth pub sysbody sys ->
exists t rcs req count,Ya pub(strlit "ntx")count /\reached Yth pub YaiC t /\
reached YaiC t sysbody sys /\lim<=w2n rcs /\w2n rcs+w2n(YFE count)<=w2n req /\
YnG t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[YaGj]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n /\bytes=YFE n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(YaUe pub vs Args)as(n & Ntx & ->);exists(YFE n);eauto. }
destruct(YdJC(strlit "rcs")[YaGj]32 _ pub sys bo _[(24,txs)]_
M ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof B as AB.
destruct(Ybvr BlockList(strlit "logs")_ 40 Ya2l b sys bo _[(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(YdJC(strlit "reqs")req_args 56 YaiC c sys bo _[(32,rcs);(24,txs)]_
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(Yn _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.

Import Qhu Qdm Qlz.
Theorem YjcO input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists pub b bo txs rcs req count,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")count /\
reached QG.entry_call start YaW b /\reached YaW b sysbody sys /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
YnG b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(YcUh input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(F0:YnG s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YgOL s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(YaH _ _ _ _ Later);lia).
destruct(Yd17 start pub lower M(Yad _ _ _ D)U P Root Tm)
as(out & txs & c & top & C & G & Dom & Slot & Gap & Fit & H & Hi & Exact).
unfold Ya in C;rewrite Count in C;injection C as <-.
pose proof(YcUk input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(YFE count)=w2n count*16+16).
{ unfold YFE,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
assert(L:YnG pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj(N.le_refl _)Hi))|]]].
intros j x[E|[]];injection E as <- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(YiSP pub sys out txs _(path_mapped _ _ _ _ M Root)L Later)
as(y & rc & reqs & c & C & Y & Next & Rc & Req & Fields2).
unfold Ya in C;rewrite Count in C;injection C as <-;rewrite Bytes in Fit,Req.
pose proof(Yn _ _ _ _ _ _ Root Y)as Yroot.
destruct(YgTm y sys out(w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)
ltac:(intros off v[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Fields2 Next)as(b & B & LaterB & Fb).
pose proof(Yn _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)U P Full ltac:(pose proof(YaH _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(Ya5 _ _ _ _ LaterB)as[(Bad & _)|(phrase & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOz _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & next & Sk & EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _(conj _ AfterFields))));lia.
Qed.
End Qcsd.

Module QpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn QatM QET QaN QZ QvY QdZ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbXr QbXs QEu QFT Ql7 QdT Qfd Qe3.
Import Qb9t Qb2L QbCR QfB Qe9 Qb7 QZ3.
Import Qcsd Q0f.
Definition Ypp {F}(start first:state 64 F)bo arr:=
exists pub count txs rcs,reached QG.entry_call start Yth pub /\Ya pub(strlit "ntx")count /\
YnG first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr.
Theorem YavF input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
Yl first=Yl b ->YbO first bo arr pl rows n bs ws ->
Ypp start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YjcO input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & txs & rcs & req & cnt & Pub & Count & At' & _ & Space & Tx & Rc & Fields).
assert(b'=b)by(exact(YfZ start b' b(proj1 M)At' At));subst b'.
assert(F:YnG first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(YnG(Yl first)out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F))56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End QpB.

Module Qly.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import QjX QdD QI9 QhW Qmu Qb7 Qc1.
Definition YpD {F}(s:state 64 F)bs bo arr:=
forall hp items,List.Forall2(YaP s bs)(block_rows++[YaC])items ->
(forall r,List.In r items ->Yay s hp r) ->YaoF bo arr items.

Theorem YcZZ {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YbO pre bo arr pl rows n bs c ->
Yj m bo 24=Yj pre bo 24 /\
forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall h os fs,List.Forall2(YaP m bs)(block_rows++[YaC])os ->
List.Forall2(YaP m tx)tx_rows fs ->
YdC m h(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(os++fs) ->
Yo pre tx /\w2n arr+128<=w2n tx /\
List.Forall2(YaP pre bs)(block_rows++[YaC])os /\
(forall r,List.In r os ->Yay pre tx r) /\
forall r,List.In r fs ->forall b bytes,YV r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run((Bs & PlLo & PlEnd & RowsMin & RowsEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _).
destruct Ix as(hp & journal & buf0 & items & r & H & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
destruct(YtK start pre m lower M B At U P Cut Run)as(base & Ptr & T & Bg & Dom & Byte & Older).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' & _ & _ & _ & _ & _ & BsEnd & _ & _ & Ts & _);rewrite T in Ts;injection Ts as <-.
pose proof(Ybn8 pre m bs hp items ltac:(lia)BsEnd Dom Older Bl)as Bm.
assert(Gm:YdC m hp(YB9 bs pl rows n journal bo arr buf0)items).
{ refine(YwA pre m hp hp _ items Gr(N.le_refl _)Dom Byte _).
intros item base len a I Seg[Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(Yc1 pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in *;apply Older;lia. }
assert(Same:items=os).
{ apply(Yt9 m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item(in_or_app _ _ _(or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(YMe start pre m M B At Run)as(base & stop & Low & Next & Name & Top & Al & Size & Tables).
rewrite T in Name;injection Name as <-.
destruct(YaJQ m hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh & Bind & Ordered).
assert(Eq:fresh=fs).
{ apply(Yt9 m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(Y8k m stop fresh _ item Ordered I)as(endp & _ & Max & Ready).
exact(Yawl m endp stop item Ready Max).
- exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(Y8k m stop fresh _ item Ordered I)as(endp & Min & Max & Ready).
pose proof(proj1(Yc1 m endp item b bytes Ready Sg));lia.
Qed.
Theorem YaCF {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YbO pre bo arr pl rows n bs c ->YpD pre bs bo arr ->
Yj m bo 24=Yj pre bo 24 /\
forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(YcZZ start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word & Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply Yh6t;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold YS,Yc5;left.
destruct C as(_ & (idx & hp & key & l & block & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _);lia.
Qed.
End Qly.

Module Qn7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import QjX QdD QI9 QhW Qmu Qb7 Qc1.
Import Qly Qmb Qd4.
Definition YtS {F}(s:state 64 F)bs(property:list table_instance->Prop):=
forall hp items,List.Forall2(YaP s bs)(block_rows++[YaC])items ->
(forall r,List.In r items ->Yay s hp r) ->property items.

Theorem Yb4M {F}(s t:state 64 F)bs pl rows n bo arr c hp(property:list table_instance->Prop):
YbO s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qd4.older_words s t hp ->
YtS s bs property ->Yj t bo 24=Yj s bo 24 /\YtS t bs property.
Proof.
intros((_ & PlLo & PlEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _)
H Dom Byte Older Sep.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(Ybn8 s t bs hp items ltac:(lia)ltac:(lia)Dom Older Bl)as Bm.
assert(Gm:YdC t hp(YB9 bs pl rows n journal bo arr buf)items).
{ refine(YwA s t hp hp _ items Gr(N.le_refl _)Dom Byte _).
intros item base len a I Seg[Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(Yc1 s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in *;apply Older;lia. }
assert(Eq:xs=items).
{ apply(Yt9 t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl(fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem YgtB {F}(s t:state 64 F)bs pl rows n bo arr c hp:
YbO s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qd4.older_words s t hp ->
YpD s bs bo arr ->Yj t bo 24=Yj s bo 24 /\YpD t bs bo arr.
Proof. exact(Yb4M s t bs pl rows n bo arr c hp(YaoF bo arr)). Qed.

Definition Yc8x(limit:word 64)(items:list table_instance):=
forall r,List.In r items ->forall b bytes,YV r b bytes ->w2n b+bytes<=w2n limit.
Theorem Yind {F}(s t:state 64 F)bs pl rows n bo arr c hp:
YbO s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qd4.older_words s t hp ->
YtS t bs(Yc8x hp).
Proof.
intros Cat H D B Mem;refine(proj2(Yb4M s t bs pl rows n bo arr c hp(Yc8x hp)Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_ & _ & (h & j & buf & items & tab & Ptr & _ & _ & _ & _ & _ & Bl & Gr & _) & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(X:xs=items).
{ apply(Yt9 s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(Yc1 s hp r base len(proj1(proj1 Gr r I))Seg)).
Qed.

Theorem YdqZ {F}(start s t:state 64 F)lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ypd s ->evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->
YbO s bo arr pl rows n bs c ->YpD s bs bo arr ->
Yj t bo 24=Yj s bo 24 /\YpD t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YbdE start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(YgtB s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End Qn7.

Module Qaod.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qar Qbx Qaq Qa9 QaI QaO.
Open Scope N_scope.

Lemma Yhn0 {F}(s:state 64 F)hp msg first ak(stop:word 64)aa_row ak_row:
Yv aa_row=first ->Yv ak_row=ak ->w2n first+88<=w2n ak ->
Yas aa_row=20 ->table_stride aa_row=24 ->Yas ak_row=52 ->table_stride ak_row=56 ->
Yaj s msg 152 first ->Yaj s msg 160 ak ->
Yay s hp aa_row ->Yay s hp ak_row ->
Yat(fun b len=>b=ak /\len=w2n stop-w2n ak)aa_row ->
(forall b len,YV ak_row b len ->w2n b+len<=w2n stop) ->
List.Forall2(YaP s msg)message_access_rows[aa_row;ak_row] /\
YdC s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map Yv[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(Yv r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:Yv aa_row<>Yv ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:Yat(YV ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(Yc1 s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak(w2n stop-w2n ak)d size(conj eq_refl eq_refl)D);unfold YS;lia. }
split.
- unfold message_access_rows;constructor;[unfold YaP;rewrite Addr;auto|].
constructor;[unfold YaP;rewrite KeyAddr;auto|constructor].
- split.
+ split.
* intros r[<-|[<-|[]]];split;try assumption;intros b len d size[].
* intros r q[<-|[<-|[]]] [<-|[<-|[]]]N;try congruence;[exact Cross|exact(YCx _ _ Cross)].
+ split.
* cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
* intros r[<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qaod.

Module Qcse.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qar Qbx Qaq QcV QbC Qa9 QFq.
Open Scope N_scope.

 
Lemma YgdJ {F}(s:state 64 F)fence first top owns old warm:
YdC s fence owns old ->List.NoDup(map Yv old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->
YdC s top(fun _ _=>False)warm ->List.NoDup(map Yv warm) ->
(forall r,List.In r warm ->w2n first<=w2n(Yv r)) ->
YdC s top(Yag owns fence first)(old++warm) /\List.NoDup(map Yv(old++warm)).
Proof.
intros(Old & OldPairs)NoOld Range Before After(Warm & WarmPairs)NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->YV r b len ->w2n b+len<=w2n fence)
by(intros r b len I Seg;exact(proj2(Yc1 s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->YV r b len ->w2n first<=w2n b)
by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(Yc1 s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->Yat(YV r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+ intros r Member;apply in_app_or in Member as[O|W].
* split;[exact(Yawl s fence top r(proj1(Old r O))ltac:(lia))|].
intros b len d size[Reg|[-> ->]]Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
* split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+ intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
* exact(OldPairs r q R Q Ne).
* exact(YCx _ _(Cross r q R Q)).
* exact(Cross q r Q R).
* exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r & <- & I);apply in_map_iff in R as(q & Eq & J).
specialize(End r(Yv r)88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in *;lia.
Qed.
End Qcse.

Module QD6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qcse QbX QgA QPk QcP QaA Qaq Qar Qbn QaT Qa9 Qas QbC Qb5 Qad Qbx QSj QgJ QcV QZ Qbb Qae QaO.
Open Scope N_scope.

Definition Y7s {F}(s:state 64 F)bs tx fence:=
exists old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
forall r,List.In r(old++fresh) ->Yay s fence r.

Theorem YjZk {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:
let builder:=BuilderKeyBuffer buf in
YaV e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,
List.Forall2(YaP e bs)(block_rows++[YaC])old ->
List.Forall2(YaP e tx)tx_rows fresh ->
YdC e hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
YaoF base arr(old++fresh)) ->Yo e fence ->
Yo site top ->aligned 3 top ->w2n top<=w2n Yy ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(YaP site msg)message_access_rows warm ->
YdC site top(fun _ _=>False)warm ->List.NoDup(map Yv warm) ->
(forall r,List.In r warm ->w2n first<=w2n(Yv r)) ->
YaR site bs tx msg fence first
(YOL(YR bs pl rows n bo arr tx log builder fence first)base arr) /\ Y7s site bs tx fence.
Proof.
intros builder(h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->YV item b len ->
YA b len a ->memory site a=memory e a).
{ intros item b len a In Seg[Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(Yc1 e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Seg]).
unfold YS in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(Ybaj e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G(N.le_refl _)
ltac:(pose proof(w2n_lt h);lia)ltac:(pose proof(w2n_lt h);lia)Dom Byte
ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
assert(Range:forall b len,YOL reg base arr b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|unfold Yc5;lia]. }
destruct(YgdJ site h first top(YOL reg base arr)(old++fresh)warm
(Yesl site h reg _ base arr Old ReceiptGap)ND(fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia)ltac:(lia)Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size[[O|New]|Rec]Sg;apply(Apart b len d size);try exact Sg;unfold Yag,YOL;tauto.
- intros b len[[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len(or_intror Rec))];try lia.
Qed.








Definition YLR {F}(site:state 64 F)(msg fence first:word 64):=
exists top warm,Yo site top /\aligned 3 top /\w2n top<=w2n Yy /\
w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n top /\
List.Forall2(YaP site msg)message_access_rows warm /\
YdC site top(fun _ _=>False)warm /\List.NoDup(map Yv warm) /\
forall r,List.In r warm ->w2n first<=w2n(Yv r).
End QD6.
