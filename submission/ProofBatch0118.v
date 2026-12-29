From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0026 ProofBatch0015 ProofBatch0005 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0037 ProofBatch0028 ProofBatch0034 ProofBatch0007 ProofBatch0033 ProofBatch0012 ProofBatch0038 ProofBatch0013 ProofBatch0001 ProofBatch0039 ProofBatch0035 ProofBatch0095 ProofBatch0051 ProofBatch0052 ProofBatch0069 ProofBatch0003 ProofBatch0047 ProofBatch0042 ProofBatch0075 ProofBatch0073 ProofBatch0076 ProofBatch0070 ProofBatch0055 ProofBatch0067 ProofBatch0059 ProofBatch0045 ProofBatch0056 ProofBatch0060 ProofBatch0068 ProofBatch0072 ProofBatch0044 ProofBatch0043 ProofBatch0049 ProofBatch0046 ProofBatch0063 ProofBatch0117 ProofBatch0057 ProofBatch0053 ProofBatch0078 ProofBatch0054 ProofBatch0087 ProofBatch0065 ProofBatch0021 ProofBatch0050 ProofBatch0040 ProofBatch0029 ProofBatch0019 ProofBatch0061 ProofBatch0091 ProofBatch0080 ProofBatch0106 ProofBatch0027 ProofBatch0066 ProofBatch0081 ProofBatch0077 ProofBatch0090 ProofBatch0083 ProofBatch0082 ProofBatch0088 ProofBatch0084 ProofBatch0089 ProofBatch0062 ProofBatch0064 ProofBatch0058 ProofBatch0011 ProofBatch0041 ProofBatch0008 ProofBatch0020 ProofBatch0025 ProofBatch0017 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0074 ProofBatch0092 ProofBatch0071 ProofBatch0086 ProofBatch0079 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0103 ProofBatch0111.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qa0h.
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
Import Q9i Qvy QaC QSh.
Import Q4h.
Import Q56 Qfb.
Import Qaac Q0m QZX.
Import QVE Q4g.
Import QcZH.
Lemma YiAx {F}(s t:state 64 F):
Ya s(strlit "nal")(n2w 0) ->follows_route YaL6 Y7a s YA2 t ->
Ya t(strlit "nkeys")(n2w 0).
Proof.
intros Nl Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst;match goal with E:evaluate(YbeM,s)=(None,u) |- _=>pose proof E as Put end.
destruct(Ybi _ _ _ _ Put)as(Lu & _).
inversion D1;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _=>cbn[eval]in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _=>cbn[eval]in E;injection E as <- end.
inversion Loop;subst;lazymatch goal with E:evaluate(YWa,?st)=(None,?last)|-_=>assert(N:Ya st(strlit "nal")(n2w 0))by(apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite Lu;exact Nl]]);rewrite(YjMP st last(YaS _ _ _)N E);apply Yav;[discriminate|apply YaS]end.
Qed.
Lemma Ydtv {F}(s t:state 64 F)array:
code s=Yi ->Yo s array ->w2n array<=w2n Yy ->Ya s(strlit "nal")(n2w 0) ->
follows_route(binding_tail::YaL6)Yop s YA2 t ->
Ya t(strlit "nkeys")(n2w 0).
Proof.
intros C Hp Fit Nl(q & u & [= <-] & Edge & Path).
destruct(Ybba s u array 0 C Hp Fit Nl eq_refl Edge)as(_ & _ & _ & _ & _ & Lu).
apply(YiAx u t);[unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Nl|exact Path].
Qed.
End Qa0h.

Module QaRZ.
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
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QEz QaGV Qiu QahG Qaf Qafg QaVa Qci Qao Qaik QA9 QbNW Qbv Qbe QaM Qkb Qkg Q7G Qbg Qr1 Qbu.
Import alignment.
Import QbGi QZ.
Import Qa3 Qcw QcI Qdg Qd8 Qax Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1 Qah Qabg Q7m QaL Qee Qff Qw3 QbY Qbdg QnG Qbc Qan Qa0.
Import QX5 QbJx QwL Qb7.
Import QbCT QbCS Qb2M Qag Qbg Qafg Qkg QaGV QbNW.
Import Qbe Qbu QA9 Qaik QahG Q7G QaVa Qci QaM QcG Qct QEz.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qav QcD Qf4 QpO QBA QeQ QfJ Qhg QkX Qc9 QxJ QwX Qr4 QaI.
Import Qse Qah QbV Qfu QvE Qdz.
Import Qq3 Qf2.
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
Import Q9i Qvy QaC QSh Q0m.
Import Q4h Q56 Qa3 Qdf Qr8 Qd9 Qnf QaU QEY QX5 QahG Qkb QbXq QEu QAc QaP Qbd.
Import Qn0 Qa8 QaVa QA9 QG Qb7 QcG Qad Qtr Ql7 Q7G Qbv.
Import Qcsa QbGi QbJx QbCS Qb2M Qiu QEz.
Import QwL QLu QiK QaGV Qafg Qkg Qbg.
Import extra.
Import QG QJ Qbi QQ Qpq QcS Ql9 QBb Qtm QD9 Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qao QcI Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qn0 QDT Qan QbY Qjr.
Import QaJL QaFB Qad QbSA Q3L QiK Qbg Qa8 Q7G QA9 QaM Qbu Qbd QaHX Qai.
Import QD2 QQL QbJy QchN QaAj Qth Qawo QabJ Qkg.
Import Qcsi QaUq Qbne Qaik Qafg QBA QbI.
Import QbSB QbCS QbCT QbJx QbGi QQ0 Qa3 QdP Qcw QaF QarL.

Import QaY2 Qa0h QaPq QaMX QaQx QaPY QaKf Q4g Q5a QcGS QaTd QbNX QfC QpR QbO Qcu Qlb Qah QZX QZW QEz QaZ QOe QSN Qax Qct QnV Qam Qiu Qg1 QbXt Qcsh QcL Qayl Qf1 Qaq QQM Q3U Qiq Qf9 Qwa QbG Qjv QcB Qan4 QaHR Q38 Qaw QY QZ.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true
|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&
match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:
first_before YCy YmV Yeo=Some Yop /\
first_before(Yfy "al_keys")YmV Yop=Some YA2 /\
route_marks_off(binding_tail::YaL6)(Yfy "al_keys")Yop=true /\
spine_slot YmV(strlit "al_addrs")YA2=true /\spine_slot YmV(strlit "nal")YA2=true /\
spine_slot(Yfy "al_keys")(strlit "te")Yop=true /\
YjK[]YA2=true /\YhO YA2=true /\
excludes_site YlV YC7 YA2=true /\
forallb(YaE(Yfy "m")Qct.writer_family)(functions guestAst)=true /\
Yfy "m" Ylo=true /\
keeps_key(strlit "heap_ptr")(fun _=>false)YWa=true /\
decls_good Yat0 QG.entry_call=true /\
spine_slot YmV(strlit "nkeys")YA2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yhzb {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->
caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

Lemma YfzH {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->
caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[-> Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm & Kd) & Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as <-.
+ destruct(YzM _ _ _ _ _ _ Nm Path)as(mid & E & P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(Yhzb _ _ _ _ _ _ _ _ Nm Path)as(v & Ev & Sh & P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(YQm _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & _ & _ & Edge & P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.

Definition Yea0(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:
forallb(YaE Yea0 YlE)(functions guestAst)=true /\
forallb(YaE Yea0 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfrf {F}(start u:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yop u ->
lower<=clock u ->Yo u hp ->aligned 3 hp /\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C & I).
assert(A:Y7 u).
{ refine(YkX Yea0 start u Yop lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold Yo in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.

Lemma YlJv {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(YgLe a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route(List.repeat seq_second 7)Y1t bound YtG sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]Y1t)a Y1t bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]Y1t ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Ydn9 a bound(strlit "m")(strlit "msg_new")[]Y1t mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YdG8(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Run M)).
destruct(YgPk 7(strlit "m")176(fun _=>false)Y1t YtG message_stores_checked b sn mv Tail Mb
ltac:(apply YaS)ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold Yo in Htab;rewrite Gsn in Htab;change(Yo z tab)in Htab.
unfold Yo in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(Ydy9 mv(n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yo z top)in Top;unfold Yo in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YGh 20 32)YMM ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Ydn9 sn s1(strlit "aa")(strlit "htab_new")(YGh 20 32)YMM tab Ms ltac:(unfold Yo;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split;[intros k Ka Km;rewrite E2,YgK by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite YgK by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.

Example loop_keeps:
Qcw.keeps_local(strlit "al_addrs")YWa=true /\Qcw.keeps_local(strlit "nal")YWa=true /\
forallb(Qah.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma Ygjx {F}(u t:state 64 F)array n:
code u=Yi ->Yo u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
follows_route(binding_tail::YaL6)Yop u YA2 t ->
Yo t(Yaa array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array /\Ya t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(Yaa array(n2w((n+1)*8))) /\w2n(Yaa array(n2w((n+1)*8)))<=w2n Yy.
Proof.
intros C H Fit Nl Small(q & u1 & [= <-] & Edge & Path).
destruct(Ybba u u1 array n C H Fit Nl Small Edge)as(A & Room & Limit & _ & G & L).
destruct loop_keeps as(Ka & Kn & Closed).
assert(Kloop:Qah.keeps_key(strlit "heap_ptr")(fun _=>false)YWa=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2 & w1 & [= <-] & E1 & q3 & w2 & [= <-] & E2 & q4 & w3 & [= <-] & E3 & q5 & w4 & [= <-] & E4 & _ & ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[YbeM]=>
destruct(Ybi _ _ _ _ S)as(L1 & G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yop u)Edge)E1)E2)E3)as Rst.
pose proof(YN _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YWa,?st)=(None,?fin)|- _=>
pose proof(Yao(strlit "heap_ptr")(fun _=>false)Closed(YWa,st)Cst Kloop _ _ R)as Kh;
pose proof(YeV(strlit "al_addrs")(YWa,st)Ka _ _ R(or_introl eq_refl))as La;
pose proof(YeV(strlit "nal")(YWa,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yo;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yaa array(n2w((n+1)*8)))));
rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!YgK by(unfold YLQ;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!YgK by(unfold YLQ;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.


Lemma YleO(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(Ygh array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold Ygh;rewrite word_mul_n2w,Yq;lia. Qed.

 
Definition Ybbk {F}(u:state 64 F)(array:word 64):=exists n be key,
Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key /\
w2n key+27<=w2n array /\w2n YF<=w2n key /\
(0<n ->exists tx records,Ya u(strlit "tx")tx /\Y24 u tx records array array n /\
Yj u tx 216=panSem.Word(n2w n) /\YanQ u tx).

 
Theorem YiCC {F}(start e a:state 64 F)lower mv tx:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yuq Yat0 start ->
reached QG.entry_call start Yeo e ->
caller_path YmV Ylo a Yeo e ->lower<=clock a ->
Yo a mv ->w2n mv<=w2n Yy ->
Ya e(strlit "tx")tx ->Yagx e tx(fun k=>w2n YF<=w2n k) ->
(forall u array,caller_path YCy Yop u Yeo e ->Yo u array ->
Ybbk u array) ->
warming_listed_rows a /\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YF<=w2n k).
destruct lr_checks as(F1 & F2 & Off & SlA & SlN & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & SlK).
destruct output_floor_checks as(_ & Closed & _).
destruct(Yzh _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YbAh start u Yop M B eq_refl Ru)as(array & H & ArrLo & _).
assert(Hu:Yo u array)by exact H.
destruct(Yfrf start u lower array M B U Sv Ru Tu Hu)as(Al & Lim).
destruct(Inputs u array PE Hu)as(n & be & key & Nl & Small & Be & Cell & Low & BeneK & Rows).
 
pose proof K as(L & _).
pose proof L as(p' & n' & ws & _ & _ & _ & _ & _ & (hp & fp & sp & Ptr & Ok & Room & Region) & _).
assert(Band:YgZo e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YdTU e tx q nn j L Bq Bn J)as(hp' & fp' & sp' & Ptr' & _ & _ & Hi).
destruct Ptr as(Hp & _);destruct Ptr' as(Hp' & _);rewrite Hp in Hp';injection Hp' as <-;exact Hi. }
assert(He:exists h,Yo e h /\w2n hp<=w2n h /\w2n h<=w2n Yy).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_ & Up & _);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YiCw start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu & Ku).
set(stop:=Yaa array(n2w((n+1)*8))).
 
destruct(Yzh _ _ _ _ _ _ _ PU F2)as(t & PUT & PTA).
pose proof(YfzH _ _ _ t Yop u Off address_array_route PUT)as Route.
destruct(Ygjx u t array n Cu Hu Lim Nl Small Route)as(Ht & Aat & Nat & RoomS & LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx /\Y24 u tx records array stop n /\YaB5 u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & _).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as <-.
exists records;split;[exact Txu|split;[exact(YimO u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208 & _ & _).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in *;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yaa array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YaFU t stop array(n+1) /\Ybgv t array(n+1)P0).
{ destruct Rows' as[Z|(records & Txr & Ins & Kr)].
- exact(YgfE u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgfE u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded & Keyed).
 
destruct(YfeT start u array M B Ru Hu)as(te0 & Teu & TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in *;rewrite(YBr _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YdAF start e YA2 t M B Re
(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YasM Yat0 guest_store_good QG.entry_call start YA2 t(proj1 M)Decls Gs Rt)as(Gt & _).
 
assert(NoInit:forall q st args,reached YA2 t q st ->YJ q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Ft:YjF(Ykk(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ym0 YA2 t(w2n stop)(proj1 Mt)NoInit(Yfy "m")ExM Marks Pure Ft Ylo a
(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha & Hha & Lha & _).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as <-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in *;rewrite(YBr _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in *;rewrite(YBr _ _ _ _ _ _ PTA SlN);exact Nat).
 
assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(Ydtv u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & Lw).
exact(Ye0i u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k & Nkt & Kb);exists k;split;[unfold Ya in *;rewrite(YBr _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
 
intros sn s1 tab Rsn Edge Htab.
destruct(YlJv a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc & Room2 & Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in *;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Bounded j J)as(SlotRoom & key0 & Mt0 & K27).
destruct(Keyed j J)as(k0 & Mk & Pk).
rewrite Mt0 in Mk;injection Mk as <-.
set(slot:=Ygh array(n2w j)8)in *.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply YleO;change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YF)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(Yud s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,Ygh;rewrite word_mul_n2w.
apply(YdwZ array(j*8));[change(w2n YF)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|
change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(YjuV t stop te0 Yc3 Yc2 slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QaRZ.

Module QckW.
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
Import QA9 QOe Qbv Qan QbY Qad Qae QZ QnV QSN QU QaPq QckV QcKR Qcr Qbu Qam QEY Qa3 Qd9 Qkg QaM QQ Qaa QJ Qaf QY QN QnH Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdEK QdEL QEz QaRZ QaPY QaMX QbNV QZX QaZ QaTd QOb QbNX Qf1 QG Qai Qab Qiu QZW Qnx Qao Qlb QcI Qa3 Qax Qdg QfC QaKf Qct QaN QT QcA Qdw QBy.
Example count_pointer_slots:
spine_slot YCy(strlit "te")YamL=true /\
spine_slot(Yfy "al_keys")(strlit "tx")Yop=true /\
spine_slot YmV(strlit "te")YA2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiCH {F}(e u:state 64 F)te:
mapped e ->Yo e te ->
caller_path YCy Yop u Yeo e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YQm YCy Yop u e(strlit "te")One(strlit "te_new") []YamL eq_refl Path)
as(pc & ls & rt & val & z & (vs & _ & L & _) & Run & _ & Tail).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QBy.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h & Name & -> & _).
change(Yo e h)in Name;unfold Yo in H,Name;rewrite H in Name;injection Name as <-.
unfold Ya;rewrite(YBr _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YjUT {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yuq Yn9 e ->Yuq Yat0 start ->
reached QG.entry_call start Yeo e ->caller_path YmV Ylo a Yeo e ->
lower<=clock a ->Ya e(strlit "tx")tx ->Yo e te ->w2n YF<=w2n tx ->
w2n tx+8<=w2n te ->Yj e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path YCy Yop u Yeo e ->Yo u array ->
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
Ya a(strlit "te")te /\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1 & F2 & Off & _ & _ & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & _).
destruct(Yzh _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
destruct(Yzh _ _ _ _ _ _ _ PU F2)as(t & PT & PA).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YfzH _ _ _ t Yop u Off address_array_route PT)as Route.
destruct(YbAh start u Yop M Base eq_refl Ru)as(array & Hu & _).
assert(Tu:lower<=clock u)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Yfrf start u lower array M Base U P Ru Tu Hu)as(_ & Limit).
destruct(Count u array PE Hu)as(n & Nal & Fit).
pose proof(YiCH e u te Me Hte PE)as Teu.
destruct(YfeT start u array M Base Ru Hu)as(te' & Te' & Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as <-.
destruct(YcDY start e Yeo M Base eq_refl Re)as(h0 & H0 & _ & Limit0 & Al).
unfold Yo in Hte;rewrite Hte in H0;injection H0 as <-.
assert(Hlim:w2n te<=w2n Yy)by exact Limit0.
pose proof(YjcB e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(Ygjx u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht & _ & _ & End & EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_ & TxS & TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(YBr _ _ _ _ _ _ PT TxS),(YBr _ _ _ _ _ _ PE QaPY.environment_tx_slot);exact Tx. }
assert(Head:Yj t tx 0=Yj e tx 0).
{ unfold Yj;rewrite(proj1 WORD_ADD_0).
destruct Route as(q & b & [= <-] & Edge & Build).
destruct(Ybba u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(YgmK b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YcPx start e u tx te M Re PE Hte Old Hlim). }
pose proof(YdAF start e YA2 t M Base Re
(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YasM Yat0 guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(YBr _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_ & Closed & _).
assert(NoInit:forall q st args,reached YA2 t q st ->YJ q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
set(stop:=Yaa array(n2w((n+1)*8)))in *.
assert(Ft:YjF(Ykk(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ym0 YA2 t(w2n stop)(proj1 Mt)NoInit(Yfy "m")ExM Marks Pure Ft Ylo a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h & Hha & Lha & _).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as <-;lia. }
exact(Yif6 t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
Qed.
End QckW.

Module QaQE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ Qn0 Qaa QU Qam Qtm QSN QOe Qkg QaM QaZ Qd5 QBb QqT Qanm Qih Qan QaN Qai Qaw QaHR QaKf Qan4 Qg1 QQ QN QT Qau QY Q38 Qaj Qab Qad QZ QOu Qoa.
Open Scope N_scope.
Local Opaque guestAst Yi.



Import QarT Q53 Q52 Q0w.
Import QasY QaPY QaTR QaTO QaTe Q0m QZX QEz QaTd QaMX QOb QFQ QaKf QaQx QasZ QcL Qax Qa8 QaN QQn Qb0 QaTk Qc2.
Import Qiq Qf9 Qbd Qaf Qae.
Local Example array_arena_exclusions:
forallb(YaE YCy YlE)(functions guestAst)=true /\
forallb(YaE YCy Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YiCv {F}(start e u:state 64 F)hp array:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeo e ->
caller_path YCy Yop u Yeo e ->
Yo e hp ->Yo u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YfeT start u array M B Ru A)as(te & Named & Order).
pose proof(YN _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YQm YCy _ u e(strlit "te")One(strlit "te_new") []YamL eq_refl Path)as(pc & ls & rt & rv & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YdHp(set_locals ls(dec_clock e))z rv Ce Run)as(ptr & G & -> & _).
change(Yo e ptr)in G;unfold Yo in G;rewrite H in G;injection G as <-.
assert(Keep:spine_slot YCy(strlit "te")YamL=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(YBr _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaS _ _ _)in Named;injection Named as <-;exact Order.
Qed.

Lemma YkrK {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yop u ->
lower<=clock u ->Y7 u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A & I).
refine(YkX YCy start u Yop lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem YcHo {F}(start pre e u:state 64 F)lower tx ts array:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yeo e ->Ya e(strlit "tx")tx ->
YanQ e tx ->Ya3B e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->
caller_path YCy Yop u Yeo e ->lower<=clock u ->Yo u array ->
Ya u(strlit "tx")tx /\Yagx u tx(fun key=>w2n YF<=w2n key /\w2n key+20<=w2n tx) /\
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
(0<n ->exists records,Yj u tx 216=Word(n2w n) /\Y24 u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(YdNy start pre lower tx M R Cut Input Named)as(_ & Pre & Keys).
assert(Header:forall off,off<=216 ->Yj e tx off=Yj pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:Yagx e tx(fun key=>w2n YF<=w2n key /\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key & K & Span);exists key;split;[|exact Span].
destruct(YdTU pre tx q n j Pre Q N J)as(h & f & st & (Hh & _) & _ & Lo & Hi).
unfold Yo in Hh;rewrite H in Hh;injection Hh as <-;rewrite Words by lia;exact K. }
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YkrK start u lower M B U P Ru Time)as(h & fp & sp & Ap & Ord).
unfold Yo in A;rewrite(proj1 Ap)in A;injection A as <-.
pose proof Width as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
assert(Old:w2n old<=w2n Yy)by exact(proj1(proj2 OrdE)).
pose proof(YiCv start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(YdRm e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia)
(fun a _ End=>YcPx start e u a old M Re Path(proj1 Ptr)End Old))as(Ku & _).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YkrB start u(proj1 M)Ru)as[Zero|(other & n & Name & Nal & Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as <-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(Yjwz u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records & Rows & Addr & Max & Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key & K & Low & High).
exists key;split;[exact K|lia].
Qed.
End QaQE.

Module QaR0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ Qn0 Qaa QU Qam Qtm QSN QOe Qkg QaM QaZ Qd5 QBb QqT Qanm Qih Qan QaN Qai Qaw QaHR QaKf Qan4 Qg1 QQ QN QT Qau QY Q38 Qaj Qab Qad QZ QOu Qoa.
Open Scope N_scope.
Local Opaque guestAst Yi.



Import QarT Q53 Q52 Q0w.
Import QasY QaPY QaTR QaTO QaTe Q0m QZX QEz QaTd QaMX QOb QFQ QaKf QaQx QasZ QcL Qax Qa8 QaN QQn Qb0 QaTk Qc2.
Import Qiq Qf9 Qbd Qaf Qae.
Import QaQE QaRZ QaPq QQ0 Qiu QaFA QnV Qbw.

Lemma YfMp {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Lemma Yga9 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Yuq Yat0(set_clock k s0).
Proof.
intros D;change(gl_map Yat0(locals s0));rewrite(YfMp _ _ _ D);apply YaVM.
Qed.

Definition Ye0h {F}(s:state 64 F)(array:word 64):=exists be key,
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key /\
w2n YF<=w2n key /\w2n key+27<=w2n array.

Theorem YiYC {F}(start pre e a:state 64 F)lower tx ts:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yeo e ->Ya e(strlit "tx")tx ->
YanQ e tx ->Ya3B e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path YmV Ylo a Yeo e ->lower<=clock a ->
forall u array,caller_path YCy Yop u Yeo e ->Yo u array ->
Ye0h u array ->Ybbk u array /\YanQ u tx /\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be & key & Be & Key & Low & High).
destruct(Yzh _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other & Early & Tail).
pose proof(YY8 _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(YcHo start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)
as(Name & K & n & Nal & Size & Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.

Theorem Yjei input ctxt s0 k pre e a lower tx ts mv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yeo e ->Ya e(strlit "tx")tx ->
Yagx e tx(fun key=>w2n YF<=w2n key) ->Ya3B e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path YmV Ylo a Yeo e ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->
(forall u array,caller_path YCy Yop u Yeo e ->
Yo u array ->Ye0h u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YCy Yop u Yeo e ->
Yo u array ->Ybbk u array).
{ intros u array Ou Hp;exact(proj1(YiYC start pre e a lower tx ts M B U P Input
At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(YiCC start e a lower mv tx M B U P(Yga9 input ctxt s0 k D)
Re Path Time Ha Limit Te Keys Inputs)as(Rows & Count);exact(conj Count Rows).
Qed.
End QaR0.

Module QasC.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import QasN QagR QpZ Qly Qc1 QQn Qb0 Qmb QL1 Qb7 QSi.
Import Q9G QSd QgF Qah QeH Qba QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame Qcx.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").

 
Lemma Ybe6 {F}(en mid:state 64 F):
evaluate(Qc1.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(YkY _ _ _ _ Fresh)as Positive.
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.

 
Theorem Ydx1 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->Ya en(strlit "tx")decoded ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path price YfP p(YdF false)m ->lower<=clock p ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
exists key ts log buf dir floor,
let regions:=Ymy(Yb79 bs pl rows n bo arr ts log buf decoded)key in
Ya p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
Ycs bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(Ymy(YoR bs pl rows n bo arr ts log buf)key)key /\
Ycs bs pl rows n bo arr ts log buf(Ymy(YoR bs pl rows n bo arr ts log buf)key)p /\
Yo en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\Yhf ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbZ6 start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YYb start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im & Tabs).
assert(Seen:reached Yar en(YdF false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YaCF start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old & Gap).
destruct(Y3r start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(Yf4P start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(YbIb m bs pl rows n bo arr ts log buf _(YfME m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G)))Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(YtK start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QasC.

Module QaQF.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.

Import Qarf QasX QadV QamM.
Import QatC Qamq Qav.
Import QasY QasZ QasB Qan4 QarT.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR QpZ Qly QQn QL1.
Import QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame Qcx.
Import Qasj QasC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfy "price")YeW(YdF false)=Some YfP /\
spine_slot YeW(strlit "tx")(YdF false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem YcSa input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
YcPv e bs pl rows n bo arr /\YpD e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
Y06 e /\exists decoded ts,Ya en(strlit "tx")decoded /\Ya e(strlit "tx")decoded /\
Yo en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
Yagx e decoded(fun key=>w2n YF<=w2n key) /\Ya3B e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path(proj1 environment_path_slots))as(p & Head & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Ydx1 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(YdF false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YeSY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=Yc5 bo arr) ->
Ymy(Yb79 bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGb e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yeq8 e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(Yd8t e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc5 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YA,Yc5;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yeq5 start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next & ef & esp & Ep & Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as <-.
exact(YdRm en e decoded hp next ef esp _(YeTr start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.

Theorem Yf4M input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
Y06 e /\exists decoded ts,Ya en(strlit "tx")decoded /\Ya e(strlit "tx")decoded /\
Yo en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
Yagx e decoded(fun key=>w2n YF<=w2n key) /\Ya3B e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(YcSa input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End QaQF.

Module QaSE.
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
Import QbNU.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).


End Pipeline.
End QaSE.

Module QaR1.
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
Import QbCQ QbNU.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).




End Pipeline.
End QaR1.

Module QaRg.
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
Import QbNU.
Import QaR1 QZ3 QEu QAG QPQ QbCQ.
Import QbCR.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).




End Pipeline.
End QaRg.

Module QaQG.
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
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu QjN Qci Qbu Qde.
Import Qwk Qly.
Import QaEa.
Import QSO.






Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Local Abbreviation tables:=(Ybvk bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\YpD s bs bo arr).

Variables guard YdtL entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yj s bo 24).










End Stages.
End QaQG.

Module Qc5Q.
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
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Import QGl Qfr QaKv QZ.
Theorem YinE {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n arr+16*n<=w2n hp ->Yajp s arr n pl ->
evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->
Yajp t arr n pl /\exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(Yau9 s t hp fp sp rv a M Ptr Ord Low Run)as(endp & _ & _ & _ & Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p & l & P & L & R);exists p,l;unfold YpN in *;
rewrite !Keep by(rewrite Yq by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(Yau9 s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)
as(next & P & O & Fit & _);exists next;auto.
Qed.
End Qc5Q.

Module Qcv0.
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
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Import QGl Qfr QaKv QZ.
Import Qc5Q QQn Qag QaH Qay.
Lemma YgdA {F}(s t:state 64 F)arr n pl:Yx t=Yx s ->
Ya5y s arr n pl ->Ya5y t arr n pl.
Proof.
intros E(Rows & hp & H & (h & fp & sp & Ptr & Ord) & Pl & Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold Yajp in *;rewrite Mem;exact Rows|exists hp;split;[unfold Yo;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaL;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End Qcv0.

Module QcKS.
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
Import Qbzf QJF Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QjX QdD QmI QbGn Qc1 Qaf QeY Qaa QkP.
Import QgF Qdm Qb2 Qej Qdh QbH.
Import QZZ Qsf QbJj QcL.
Import Qbk Qax Qct QcI QbO QjZ Qbi QaW.
Local Example loop_after_output:
(forallb(cut_entry Yid Y5I Yvo)(functions guestAst)=true /\
Ye0 Yid Y5I Yvo QG.entry_call=true /\
Ye0 Yid Y5I Yvo YeU=false /\
forallb(YaE Y5I Qct.writer_family)(functions guestAst)=true /\
excludes_site Y5I Qct.writer_family YtI=true /\
forallb(YaE Y5I YMV)(functions guestAst)=true /\excludes_site Y5I YMV YpV=true /\
Y5I Yaq=false /\Y5I(Seq YpV YrY)=false /\Y5I YeU=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YglR input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YeU head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo /\w2n bo+88<=w2n hp /\Yo head hp /\Y7 head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
destruct(YTw _ _ start head lower loop_after_output M B U P At Cut)as(bo & out & Bo & Out & H & Path).
destruct(YdAV input ctxt s0 k out bo D M Out H)as(bs & Before & Stable).
destruct(YaTy _ _ start head lower loop_after_output M B U P At Cut)as(bo' & hp & E & Hp & Gap & Limit).
rewrite Bo in E;injection E as <-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(YkX Y5I start head YeU lower);try eassumption;try reflexivity.
Qed.
End QcKS.

Module QcKT.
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
Import QbH QjX QdD QmI QbGn Qdh Qc1 Qaf QeY Qaa QkP.
Import QbXx QET QchX Qdm Qb2 Qej Qe9 QeB.
Import Qb2Q QQn QbSI.
Import QanD.
Theorem Yhi5 input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start YaCY t ->YbRl start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\YbIC start arr(w2n count)pl /\Ya t(strlit "pl")pl /\
Yj t pl 32=Word arr /\Ya t(strlit "ntx")count /\Ya5y t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Ye9 _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s & Visit & Path).
destruct(Yjda input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia)Visit Calls)as(pl & bs & n & Pl & Ntx & Front & Small & Block & Floor & Count & Rows).
destruct(Yhzh start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' & N' & C' & R & hp & Ptr & Low & High).
pose proof R as(Room & arr & cnt & A & L & Bound & Order & Size & Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yam _ _(proj1 Qmv.block_pointer_after_init)Yib s _ t(YN _ _(proj1 M)_ _ Visit)eq_refl(Yd3 _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.QanD.YlBe start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcKT.

Module QcKU.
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
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Import QGl Qfr QaKv QZ.
Import Qc5Q QQn Qag QaH Qay.
Import Qcv0.
Theorem YjjI {F}(start s t:state 64 F)arr n pl:
mapped start ->reached QG.entry_call start Yd1 s ->evaluate(Yd1,s)=(None,t) ->
Ya5y s arr n pl ->
(forall en z ret,reached Yd1 s Yar en ->evaluate(Yar,en)=(Some(panSem.Return ret),z) ->
Ya5y en arr n pl ->Yajp z arr n pl) ->Yajp t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaQ YI Yd1 s)as(k & Work).
destruct(YbEt s t k(proj1 Ms)Run Work)as(d & dz & en & z & tx & ret & dc & pc & D & _ & _ & Dom & Code & Begin & Mid & End & Exec & _ & _ & Visit & _).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold Yajp;rewrite Same;fold(Yajp z arr n pl).
apply(Process en z ret Visit Exec), (YgdA dz en _ _ _ Mid).
destruct(YgdA s d arr n pl Begin Inp)as(Rows & h & Hp & (hp & fp & sp & Ptr & Ord) & Below & Fit).
unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(YinE d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After & next & P & O & Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcKU.

Module QaJk.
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
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Import QQn QaN QanD Qb2Q Qcv0 QaW QbSI QbH Qau Qai Qaj Qbk5.
Import SourceSemantics.
Import QcKS QcKT QcKU Qah Qmv ProtectedGlobal.
Import QbXx QbR QZ QaL Qan QgF Qahh Qih QdZ.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Seq YeU Ygg)init ->lower<=clock init ->YbRl start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\Yho start pl /\Ya9 start pl /\YbIC start arr(w2n count)pl /\Ya init(strlit "ptxs")arr /\Ya init(strlit "ntx")count /\Ya5y init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _ transaction_pointer_path C Visit)as(s & At & Path).
destruct(Yhi5 input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia)At Calls)as(pl & arr & count & bs & Bs & PlFit & Size & Order & Track & Pl & Cell & Num & Table).
assert(Time:lower<=clock s)by(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia).
pose proof(YgDM input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(YgDO input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p & mid & [= <-] & E1 & q & last & [= <-] & E2 & _ & <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v |- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(YbRd s _ _ _ _ Addr Cell Read)as -> end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import QbYW.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End QaJk.

Module QdEN.
Import Base Classical.
Import words alignment.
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
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import QaN QcvY QbYW QQn QYt Qafk QcvZ Qan.

Import QbHi.

Theorem YkhK {F}(start en:state 64 F)lower(bs tx:word 64):
mapped start ->reached QG.entry_call start Yar en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->
YCN iter /\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
Ya en(strlit "tx")tx ->
exists key,Yj en tx 152=panSem.Word key /\
(key=n2w 0 \/w2n YF<=w2n key /\w2n key+20<=w2n bs) /\
forall hp,Yo en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(Ybja start en M R)as(u & At & Edge & G & Mem & _).
pose proof(YaH _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(YfQA start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(YaH _ _ _ _ To);lia)Site)))
as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & K & Low & top & fp & sp & Ptr & Ord & Fit).
pose proof(YdNx u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as <-.
destruct(Input iter ltac:(pose proof(YaH _ _ _ _ To);lia)Site)as(Bd & Hi).
pose proof(Ydkv iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yj in *;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yo in H;rewrite G,(proj1 Ptr)in H;injection H as <-;exact Fit.
Qed.
End QdEN.

Module QaRh.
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
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import alignment.
Import QpZ QnZ QdT QaS QbHi Qafk QQn Qan.
Import Qae9 QaJk QdEN QbYW QaKv QZ.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(YhA first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem YiYL en(e:state 64 F)tx ts:
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->
YCN iter /\iteration_descriptor_ceiling iter) ->
reached QG.entry_call start Yar en ->lower<=clock en ->
Ya en(strlit "tx")tx ->Yo en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,Yj e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n YF<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->
YCN iter /\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd & Ceiling);split;[exact Bd|].
destruct(YewW start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_ & [_ Catalog] & _).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(YkhK start en lower bs tx M At Cut Span Named)as(key & Cell & Range & Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yj in *;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QaRh.

Module QaTS.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QaB QaRW Qafj QgF Qah QbH Qau QKS QGI QaLR Qan Qaj QaN Qba QaD QaIO QQ Qab Qai QJ Qqh Qaa QG Qby Qad Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.

Import Qo4 QJe.
Theorem YiBZ input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar en ->lower<=clock en ->
exists be bo key,(YaoV start lower ->Yltu start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YF<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached Yar en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(YJp start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(YaH _ _ _ _ ToEn)as Te.
destruct(Ydce input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(Yd3 _ _ _ _ _ Route)as ToInit;pose proof(YaH _ _ _ _ ToInit)as Ti.
destruct(Y2N start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tb.
destruct(Y3i input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed YoP=true ->reached YkD b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yam _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkD b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yam _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")YnH YkD=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached YkD b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")YnH YkD=true)R));exact BoB. }
assert(ToEnF:reached YkD b Yar en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).

destruct(YerG input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold Yo in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(YeV2 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(Ycdh start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm YoP=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm YoP=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydm YoP=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydm YoP=true)R)in N;exact(Jr log N).
Qed.
End QaTS.

Module QaUE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck QT QU QJ Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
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
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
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
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qas.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Import QD2 QamY QaJd QcT QaG QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YhgA {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=
forall hp old fresh,Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat(YcPu bs bo)item.

 
Theorem Yjqx {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
Ycs bs pl rows count bo arr tx log buf regions s ->YhgA s bs pl rows count bo arr tx log buf ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->
Ycs bs pl rows count bo arr tx log buf(fun b n=>regions b n \/YcPu bs bo b n)s.
Proof.
intros(Active & Ext & Apart)Gap Lo Room.
pose proof Active as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:Yda(Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold Yda,Ybp,journal_output_regions,YJu;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

 
End QaUE.

Module QaTl.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QasN QagR QpZ Qly Qc1 QQn Qb0 Qmb QL1 Qb7 QSi.
Import Q9G QSd QgF Qah QeH Qba QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck QT QU QJ Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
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
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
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
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qas.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Import QD2 QaJd QcT QaG QbX.
Import QadV QSO QaUE QamY Qly Qn7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").

 
Theorem YiSB {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YbO pre bo arr pl rows n bs c ->Yk4 pre bs bo ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YhgA m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(YcZZ start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YS;left;lia.
Qed.

 
End QaTl.

Module Qau4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QbR Qkg Qem QU Qau QEz Qan Qaj QaN QaD QaM QQ QD2 Q9p Qarf QamM Q3b QQL QabJ QSd QDw Qai QJ Qac QasX Qaa Qaq QaeQ QG Qaz Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.

Theorem Yb6T input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):
let small:=Ymy(YoR bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP p ->
caller_path YeW Yeo e YfP p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(YE bs) ->reg(YE bs)64) ->
query_owned reg key ->Ycs bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->Ycs bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->Yhf ts storage p ->
Ycs bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->YA b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YH<=w2n a) ->
w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeSX input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycs bs pl rows n bo arr ts log buf reg en)
by(change(Ycs bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycs bs pl rows n bo arr ts log buf small en)
by(change(Ycs bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YgWy input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:Yhf ts storage en)by(change(Yhf ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:Ycs bs pl rows n bo arr ts log buf reg bound)
by(change(Ycs bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:Yhf ts storage bound)by(change(Yhf ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(Yg2Y input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)Seen)as Rq.
destruct(YUW start p lower bo M(Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)
ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _(reached_root YfP p))as(J0 & _);rewrite J in J0;injection J0 as <-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YA b len a ->
w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YH<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))
ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;
rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))
ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qau4.

Module QP3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpZ QaTS QaTl Qau4 QaR0 QGI QaRW QSO QpB Qa8 QaPY QQL QadV Qae9 Qasj Q3b QamY Qc1 Qae8 QJ Qaf QG QU QN QT Qcx QQ Qab Qaa Qaj Qau QEz QOe QaM Qkg QgF Qaz Qf8 Qaq Qm8 QZX Qqz QaUB Qao Qae Qad Qn0 Qam Qai Qan QaE Qb0 QaMX QaRh Qb4 QaD QbX.
Import QaN QQn QaUC QcR Qbk QbR QaU Q5p.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example price_before_environment: first_before(Yfy "price")YeW(YdF false)=Some YfP.
Proof. vm_compute;reflexivity. Qed.

Import QaLp QgA Qar QD2 Qcb Qn7.
Import List.

Lemma YjCf {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:
Ycs bs pl rows n bo arr ts log buf reg s ->
YtS s bs(fun xs=>forall r,List.In r xs ->Yat reg r).
Proof.
intros((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(Yt9 s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.

Definition YecV {F}(s:state 64 F)(bs bo:word 64):=
forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->
let a:=(env+n2w 32)%w in w2n a+8<=w2n bo /\w2n(YE bs)+64<=w2n a /\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n a.
End QP3.

Module Qcv1.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.

Import Qarf QasX QadV QamM.
Import QatC Qamq Qav.
Import QasY QasZ QasB Qan4 QarT.
Import Qasj QbHi.
Import QckW QaR0 QaRZ QaQE QaPq QaMX Qnx QnV Qiu QaFA.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR QpZ Qly QQn QL1.
Import QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame Qcx.
Import Qasj QasC.
Import QaQF.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem YiYI input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0) ->Yj e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(Yf4M input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_ & tx & top & FirstName & Local & _ & _ & Keep & _ & Size & _).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as <-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yq;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yq;pose proof(w2n_lt top);lia).
unfold Yj in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(Yih8 start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.

Theorem YiYH input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
caller_path YmV Ylo a Yeo e ->lower<=clock a ->
(forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0)) ->
exists te,Yo e te /\w2n YF<=w2n te /\Ya a(strlit "te")te /\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(YdF false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yf4M input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx & key & te & Tx & _ & Floor & Hp & Room & _)&decoded & top & Named & Te & Htop & _ & Words & Keys & Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as <-.
assert(Different:Yj e tx 0<>panSem.Word(n2w 4)).
{ exact(YiYI input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:Yuq Yn9 start)by(change(gl_map Yn9(locals s0));rewrite(YfMp _ _ _ D);apply YaVM).
pose proof(proj1(YasM Yn9 guest_sizes_good QG.entry_call start Yeo e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(YjUT start e a lower tx te M B U P Ge(Yga9 input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(Yzh _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' & First & Rest).
pose proof(YY8 _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YcHo start en e u lower tx top array M B U P Input At ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)
as(_ & _ & naddr & Naddr & Size & _);exists naddr;auto.
Qed.
End Qcv1.

Module QRh.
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
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz QEz Qc2.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qax Qkb Qb7 Qa8.
Import Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qn0 QOe Qadx QiK.
Import Qann QaOJ Qm8 Qb4.
Import QaPp Qwk QLu Qbt QeK QEd QET Qe3 Qdh Qb2 Qly.
Import QQ0 Qiu QaFB QaJL QaHX.
Import QaLK QaAj QQL QSN QaN6.
Import Qamq.
Import Qasj QpZ Qae9 QasB QQn QL1 Qmb Qb0 Qan4 QarT.

Import QJe QaSE QaRg QaR1 QZ3.
Import Qcx QaEa QaQG.
Import QNW.
Import QaJk QaRh.
Import QaLp Qn7 QSO QP3.
Import QbrY.
Definition YjUS {F}(start site:state 64 F)bo arr pl rows n bs c:=
YYW start site bo arr pl rows n bs c(YE bs) /\YecV site bs bo.
End QRh.

Module Qc5R.
Import QrE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QOS QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx.
Import Qann QaOJ.
Import QaPp Qwk QLu QEd QET Qe3 Qb2 Qly.
Import QQ0 Qiu QaFB QaJL QaHX.
Import QaLK QaAj QQL QaN6.
Import Qamq.
Import QPk QD6 QNW Qew QaD.
Import QbPu Qn7 QaLp.
Import QbrY QmN.
Import QaEi QMq QaR.
Import QD2 QDw QqY Qrc QdU Qc4 QeU Qnn QfW QfN Qcs Qan Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz QZ QaI Qcp QaL.

Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qc1 Qam QaW QbN QaB.
Import Qn0.
Import Qann QLu.

Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QakZ Qame.
Import QQ0 Q3r Qsw QgJ QbX Qas Qem Qan Qad Qde QG QJ Qa8 Qbt QeK Qaa Qaw QaN Qai QbM QU QN QT QQ Qaj Qaf Qab.
Import Qew QOS.
Import QEz Qiu Qamq Qae.
Import QrE QgA QcP QaA.
Import QmN QY.
Import QMq.
Import QNW QD6.
Import QbYU QbYV Qb4p.
Import QckT Qjh.
Import QiK Qb7 Qck.
Import words.
Import asm.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci QeK Qao.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QcvW Qb4q QaaC QpZ QakZ.
Open Scope N_scope.

 
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YhA first bo arr pl rows n bs ws u ->YhA first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
(forall pre mid e,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
YbGh e bs pl rows n bo arr bo /\Y06 e /\Ybq8 e bs /\YbEX e lower) ->
forall sc,reached QG.entry_call start Ydd sc ->lower<=clock sc ->
YYW start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152 /\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Ya5u start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YbZ6 start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(YYb start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(Yf4R en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End Qc5R.

Module QckX.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.

Import Qarf QasX QadV QamM.
Import QatC Qamq Qav.
Import QasY QasZ QasB Qan4 QarT.
Import Qasj QbHi.
Import QckW QaR0 QaRZ QaQE QaPq QaMX Qnx QnV Qiu QaFA.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR QpZ Qly QQn QL1.
Import QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.


Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame.


Import Qann QaOJ Qm8 Qb4.
Import QaPp Qwk QLu Qbt QeK QEd QET Qe3 Qdh Qb2 Qly.
Import QQ0 Qiu QaFB QaJL QaHX.
Import QaLK QaAj QQL QSN QaN6.
Import Qamq.
Import Qasj QpZ Qae9 QasB QQn QL1 Qmb Qb0 Qan4 QarT.
Import QJe QaSE QaRg QaR1 QZ3.
Import Qcx QaEa QaQG.
Import QNW.
Import QaJk QaRh.
Import QaLp Qn7 QSO QP3.
Import QbrY.
Import Qcv1 QaQF QRh QasC.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem YdxZ input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter) ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
forall en m e,reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
YcPv e bs pl rows n bo arr /\Y06 e /\Ybq8 e bs /\YbEX e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(YcSa input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & _).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)
by(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(YiYL start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts
(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key & Cell & Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(YiYH input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QckX.

Module QMI.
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
Theorem YaEI input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl /\
w2n YF<=w2n cell /\w2n cell+8<=w2n bs /\YbO b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YetQ input ctxt s0 k sys lower D Sys Cut U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YfZ start b b'(proj1 M)At At')as <-.
destruct(YcUf input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(YfZ start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmH input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyQ first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows /\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QMI.

Module QVe.
Import Qac.
Import Qbu.
Import QaM.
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
Import Parameters SourceSemantics.
Import QbH Qxb QbGF Qa5o Qd5 Qah Qo4 Qqh Qb0 QaZ QG QQ QN QT QJ QaN Qai Qab QgF Qaa Qag Qa8.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdm Qdh Qej QQM Qaf Qcv.
Definition Yezh(p:prog 64):=YcII p &&negb(Yds5 p).
Fixpoint history_tail_check(p:prog 64):bool:=if YmJ p then true else match p with
|Dec _ _ _ q=>history_tail_check q
|Seq a b=>(Ylk no_reads a ||Yezh a) && history_tail_check b
|_=>false end.
Example history_tail_checked:history_tail_check Yib=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi6J {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yx a=Yx b ->P a ->P b) ->
(forall a u v,Yezh a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YmJ target fin p s ->history_tail_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(Yf6 _(@YgZ F)_ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem YbUt input ctxt s0 k initial lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(Seq YeU Ygg)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached QG.entry_call start YkD b /\
follows_route YbRr YkD b(Seq YeU Ygg)initial /\
evaluate(Yk3,b)=(None,bret) /\reached YkD b Yke h /\
Yl h=Yl bret /\clock h<=clock bret /\evaluate(Yhl,h)=(None,hret) /\clock initial<=clock hret /\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YNz start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YxG _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yk3 YqL)b)in Way.
destruct(YzM YmJ _ initial b Yk3 YqL eq_refl Way)as(bret & Beacon & Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration YmJ _ initial bret(strlit "lasth")One Yank(Seq YEv Yke)eq_refl Next)as(val & Arg & Valid & More).
destruct(YzM YmJ _ initial _ YEv Yke eq_refl More)as(h & Hash & History).
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yhl Yib)h)in History.
destruct(YzM YmJ _ initial h Yhl Yib eq_refl History)as(hret & Run & Tail).
assert(Rb:reached YkD b YqL bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkD b Yke h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkD b Yib hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YBX(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yi6J _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YN _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnH YkD=true)R));exact Bo).
pose proof(Yn _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Ydnf p Class)as[->|[->|Bad]];[| |congruence].
+ eapply YhLr;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+ exact(Yf7j input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QVe.

Module QaCP.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import Qjs Qd3 Qlt Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Qjv Ql9.
Import QkR Qk0.

Import Qou QxI QnT Qjm.
Import Qwj Qwu Qf9.
Import Qbj.
Import Qw7 Qwa.
Import QxK QyF Qzx.



Import QiG Qr7 Qfb Qi3.
Import QAz Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU.


Import QVC.


Import QJp.
Import QJY.
Import QOd.
Import QdH.
Import QU5 QcR.
Import QA2 QaC QaF QaJ.
Import Qrq QJg QJo Qzz.
Import Qfi Qnr QdG.
Import Qae3 QZd.
Import Qyf.
Import Qdu.
Import Qca QAI.
Import Qok.



Import Qqu Q37 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QBq.
Import QOG Qga.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QTM QUc.

Import Qafi Qox Qo3.
Import Q9q Q9r.
Import QLs Q9x.
Import QQl QUY Que Qac3 QacE.

Import QcO QeX QsS.
Import Qagj QQt QeJ Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl QIS QlM.
Import QXb QZL QZY.
Import Qaf1 QPC.
Import Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.
Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt.
Import Qu3 BBPc.
Import Qt7 Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import BBCopy Qqd.
Import QeP Qei QtW.

Import QOL Q69 Qd1.
Import Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni Qj8.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V Q9e Qaaz QaaA.
Import QaaQ Qcr.
Import Q44 Q79 Q43 QyI.



Import QIh Qep Qup Qoq Qh8 Qoc QaY QiR QLA QqQ Qv8.
Import Q68 Qqe.
Import Qe7 Qcz QBO Qo9.
Import QcU Qic QaR.
Import Q9Q Q6u QZe Qc5 Q4M Q8U QOC Qov QlO.
Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QMn Qis.
Import QRa QpG.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 QCz QDK Qow Qjq Qqk QwA Qm5 Qyl QBk QoZ Qcf Qoj QcJ Qet.
Import QoF Qcv QbP.
Import QRb Q1S QwM.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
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

Import QyX QjK.

Import QbY QnW.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import QaA QbC Qb5 Qbn Qbf.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2.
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
Import QNl QkQ QnD.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm.
Import QeL QOL.
Import Qbo.
Import QgR QjE.
Import Q4s.
Import Qjt QG7.



Import Qkr.
Import QdG Q9c Qn9 QG9.
Import Q7k Qzz QacY Qnr.
Import Qabd.

Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF QrQ Qrr QrL Ql1 CoreSites3 QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QP1 QadS.


Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT.
Import QacM QaeO QFK.
Import QbL Qabj Qabk QP2.
Import Qae6 Qacr.
Import Qch QaU.
Import QsD.
Import QOI.
Import QO5 QyG.

Import Qei Qfo QdF.

Import Qqj.



Import Q7L QRN Qbg QOE.
Import QIP Q4O Q5R Qae4 QabN QafA.
Import QafB.
Import Qaey QaeP Q1S.
Import Qxa QrO Qsd.
Import QQK Qadt.


Import QagI.
Import QbN QiT Qdi Qox QyE.

Import QM0 Qoc QIh.
Import QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags.
Import QagY QOw QYE QpN.
Import Qcr QxC QLE Qvf Qro Qa0.
Import Q2P.
Import QaW.

Import QjC Qj5 QlF Qdc Qan QKR.
Import Qd1 Qabg Qbr Qc5.
Import Qajp Qs6 Qh8.
Import Qakb Qagf QaiM QtW.
Import QLA QagB.
Import Qld.


Import QyW QVD QdS.
Import Qgb QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QoZ Qd6 Qoj QcJ Qet.
Import QgW QAo Q9y QC3 QTh QKb Qcd Qar Qjo.
Import Qr1 QuB.
Import QIK QbQ.
Import QLN QcA QiB Qax Qjv Qf9 QcS Qbi.
Import QmL QS7 QYc QakW.
Import QGv QakX.
Import QcB.
Import Qai QFR QA3 Qji QdC Qaa QbE Qjy QoX Qep QmV Qup Qoq Qdy QbH QbG QlA QaZ QaN QCC QaE QEy.
Import Qah7 Qjm QJq QZz QfO Qu9 QjD QoE QjZ QMl QkD Qm3.
Import QzZ Qku.
Import QdX.
Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QbV QvX.
Import Qrd QwK Qca Qbp.
Import QH6 Qun Qa1 Qek QfD.
Import Qs4 QcZ.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel.
Import Qcc QHG.
Import QJ5 QAA QwQ QdW QeO QaK Qag.
Import Qs9 Qq1.
Import QaQ Qcl Qeh Qbl Qaf QG.
Import Qaj.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Qhz Qb1 QbF QbK Q15.
Import Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QCq Qyr QZf QbA.
Import Q3C Q1j QXO QLw QSA QBm QxN QKd QaL QfB.
Import QqM Q1k Qjz.

Import QdN QO3 QQX.
Import Qma Qeg.
Import Qvk QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp QjL Qq7 Qeq.
Import QAB Qbj.
Import QnQ Qgw QpG.
Import QDF Qdd QuE QxF.
Import Q7Q QbD Qam.
Import Qcz.
Import QiR.
Import Qya QoJ QlI Qky Qc6 Qcy QcK.
Import Qp2 Qbq.
Import QdA QWo QXP QyZ Qia Qbh Qkc QbS Qpf Qcf Qb8.
Import QOf Qt7 Qau QBc.
Import QtF.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import QN4.
Import Qni Qjg.

Import Qma.
Import Qahd QQY QzD.
Import QQ4 Qjt QAC Q8F QGr Qgb QjE QoK.
Import QeN QiY.


Import QSr.
Import QdL.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBl QbL Qiu QabM Qaje Q95 QgM QlG QBq Qkp.
Import QB3 QRW.
Import Qaco QsS.
Import Qamt Qaot.

Import QeL Qaim Qqs QZq.


Import QxX Qnv Qh1 Qkb Qxp Qer QhF Qom QhS.
Import QCD.
Import Qajf.


Import Qaou Qjn QanE.

Import QHj.
Import QaTK.
Import Q7J Qsg Q2A.

Import Qamn.
Import Qtz QQl.
Import QBE.
Import QBO QdE.
Import QaTM.
Import Qhq QaHw QsN QtF.
Import Qxl.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHe QiG QhI QGC QaJ.
Import QdN Qafd.
Import Qm4 Ql3.
Import QWz QFK Qae0 Qb1 QiN.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QMG QWo QCC.

Import QLP Qn1 Qdd QlF QjC Qj5 QLN Qcl.
Import QaoB.
Import Qaos QML Qgg.

Import QmS.
Import QoL QiX QgB Qj4 Qq7 QaL Qa7 QbF QAB Qi6 QcK.

Import QeG QBe Qwn Qdr Qks QaX.

Import QPe.
Import Quv.

Import Qri Ql4 QvP QEy QxT MessageFields.


Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Q61 Qr1.
Import QzG Qj3 Qkw.
Import QaE.

Import Qxo QTi QwF Qyr QTg QOA.
Import Qk5 QajH QMD QFV Q06 QDE QdX QdS.
Import QMF QajV Qahf QBL QeO QfF QhH Qel.
Import Qaaw QFU Qvk Qpf.
Import QsG Qp2 QbA.

Import QK1.
Import QR8 Qfq.
Import Qkv Qf7 Qt3 Qjz QjA QOF.
Import QbS.
Import QamK QaoC.
Import Qqp QKo QkT QlO.




Import QRJ Qj6 Qpp QtS Qaab QG2 Qln QjN.
Import Qafx QpV QagM Qn9 QaY.
Import QpG QbE.
Import QeX Qsl.
Import QajJ QTj QbZ Qxg.

Import Qatx QaaR QiU.
Import QjR Qbv QxF.
Import Qcy.
Import Q2N QcW Qdi Qpb Qcj QIK QTV.
Import Qku QXP QKc Qb8 QnQ.
Import Qzr Qia QDb QeJ Qjf.
Import QhE Qyh QRg.
Import QyZ Q96 Qgw Qakk.
Import QL4 QI4 Qor Qbj.
Import Qadj QZS QuN QaR QmP QGu.
Import Q1l QQB.
Import Qahp QQQ.
Import QoI QSC QBw QcL.
Import QoT QEB QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import Qxq.

Import Qep.
Import Qca QM0 Qox QiT Qh8 QaC.

Import QaV.
Import Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qcc QBa.


Import QagX Qp1 Q4k QcE QbK Qbg.
Import Q3J.
Import Qet Qcf.
Import Qv6 Qar1 QPh QajO QahO Qay QaH QdG Qdn Qb6 QqD QPo.
Import QkZ Qbl.

Import QFp QBF.
Import QafY.

Import QatO Qj9 QoH QAZ QQu.
Import Qaof QTs QLv.
Import Qavc Qke QWA QahJ QUu.
Import QabB.
Import Qsb Q7p.
Import QdV QeQ.
Import QfJ Qf4 Qhg QiA Qzl.
Import Qds QfT QaF QpO Qpn Qc9 Qfu.
Import Qbs Qfw Qtc QkX.
Import QlY Qe2 QbT Qtl.
Import Qf0 Qir Qx0 Qdy.
Import QfL.
Import Qbd QWI QKr Qbe Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import QxQ.

Import Qsz Qcd.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qawl.
Import Qas.
Import QaA Qbf.
Import QcA Qdw QawK QfE QKX QdY QfS Qjx QfN QfW.

Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo Qvz Qe4 QdY.
Import QCS QbV Qpd QCe.
Import QBo QOY QPP QeE QbC Qb1.
Import QarE QbW QR4 Qe0.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka.
Import Qsz.




Import Qn5.
Import QlY.
Import Qfp Qhy.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs.

Import Qmy.
Import QM5.
Import Qjx Qdw Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QzA Qa6 Qwx QBs Qb4 Qxw Qf8.

Import QPB Q3A Q1N.
Import QVo QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import Qaz QW9.
Import QKg.

Import QNr.
Import Q5d Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach.
Import QAu.
Import Qk2 QOC Qov Qa9 QaA QaT QlZ Qar Qa4 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs.

Import Qcv QaP QaL QgV Qfw QdF Qc7.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7.
Import QBu Qc8 Qba Qdb.
Import Qdo Qats.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import Qbd Qzq Qse Qfk.
Import Qvc QCd Qc2 QbN QaB.
Import QGp Q3m Q16 QeY.
Import Qth.
Import QG QaxN.
Import QaM Qac.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.

Import Qa2 QdH QaQ Qag Qay QaH.
Import QbP Qww QaxP QdK QNg.
Import QfE Qf9 Qrv Qbt.
Import QbU.
Import QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qad QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QQt QMF QeJ QZq.
Import QsS QeX QnQ QCq QaR Qbo.
Import Qae QbL Qiu QBF.
Import Qd9 Qon.
Import QRW QhS Qxp QjM Qaa Qkp.

Import Qah Qaaw QFU Qav6 QE6 Qx9 Qdi.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.




Import QQB.

Import QacH.
Import QadA QadQ QhS QNx Qacn.
Import Qaee QjI.
Import Qaes Qaef.
Import Q8K Qakh.
Import QlM Qjg Qh9 QjP.
Import QhF.
Import Qab3 QafP Q7I Qxl QBE QoH.
Import QamZ Qla Qhw QeT QaoY QapG Que QTS QHr QZ1 Q2B QLI Qga.
Import Qd9.
Import QoT Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QaiU.

Import QjW.
Import QpP.
Import QaiT QoI Q1l.
Import QjM.
Import Qasy Qpl QauY QauZ Qau0 QR0.

Import Qzr QcO.


Import QaiR QXO QxN.
Import Qhp.
Import Qavb Q3h Qxo QlZ.
Import QiG.
Import Qqq QIY.
Import QM6.
Import Qaf4 Qkr QaiS Q1k.

Import Qge Qie.



Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP.


Import Qmh Qr1.
Import Qaer QmS QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qme QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.

Import QMs.
Import QHY QsO.

Import QwX QanN.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI.
Import QTN QwF.
Import QPv QOV QPI QPJ QxJ QJ0.
Import Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb QFL Qja.
Import QTo QTp QQ7.
Import QTG.
Import QT1 QTT.

Import QUQ QTH QUH.
Import QabY QVn.
Import QYV.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import Qauj QauR Qauk QasH.
Import Q2A QauE.
Import QsG Qgw Qp2.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QhE Qk5 Q6P QTx QCW.
Import QuN QbS QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr QX0 Qayp.
Import Qata.
Import QPf.




Import Q2J QawI QcL.

Import QLw QSA Qj7 Qko QaxR.

Import QaxY Q61 Qf7 QqM Q9s QOF Qjz.
Import QkG QR8.
Import Qt3 QeJ Qb8.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QfV Qfh QgL Qgu.





Import Qev Qd4.

Import QgO Qfs QgQ Qgo.
Import Qg2 Qg4 QgX Qg5 Qhc Qha.
Import Qhb QfP QeY.
Import Qg3 Qf5 QbR Qhv.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qe3 QeB Qeb.
Import Qfy.
Import QfS Qii.
Import QDX Qrx Qip.

Import Q4J QVu.
Import Q4b QW9 QUA Qwh.
Import QTw QRr Q5d Q4c Q5n Q5t Q5N.
Import Qpu QzR Qmj.
Import Qid Qn9 Qqs Qfb.
Import Qv6 Qj3 Qri QAe Qkw QkI.
Import Qsy QtN QAX QBi.
Import QAx Qqi QsY QCu QBP QAR.
Import QBJ QBD QD4.
Import Qzh QEV QFn Qma QFg.
Import QzG QFh.

Import QXl Qar3.
Import Qas9 Qasu QUB QasS Q8p.


Import Q71 Qaaf.


Import Qafe QacB.
Import Qahc.


Import QGP.
Import Q1s.
Import Q4j QajR.
Import Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.

Import Qqe Qaw4.
Import Qaw6.
Import QaaR QawP.
Import Qaxr Qaxs.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QaoL QauG.
Import Qayw.
Import QwI QjL.
Import Qku Qayx.
Import QawQ QHo.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import QEZ Qatl Qatb.

Import QVC.

Import QKh Qg6.
Import Qap0 QOm Qvr.
Import QgZ QB3.

Import QUS QayQ.

Import Qav5.
Import Qank Qm4 Q4u Qp1 Qke.
Import QGO QGs.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Import Qpb.
Import Qfq QyH.
Import QOR.
Import QPP.

Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S.
Import QNr QN1.
Import Qhk QKZ QZy QrT QeR QayL.
Import QaoA.
Import Qnr.
Import QPs Q0n.
Import QFC Qjf Qet QbQ Qia QpG.


Import QmM QzM Qjo.
Import QR4 QBo QOY.
Import QaEY.
Import QaO8 QBQ Qr3 Qac0.
Import QCH QBf QFG QaAh.
Import QF7 QaIJ QaF6 QaDo.




Import QZo QaUo.
Import Qd7.
Import QfO.
Import Qsb Qaxt QIX QaiY Qi7 QnA Qkb.
Import Qn3 QaZE QqB.
Import Qiq.

Import Qwj Qwa Qa3S QaYy Qa3T Qa5b QvJ Qa3U QaUl.
Import QbP QiZ Qwm QoM.
Import QkY Qs0 Qmq Q9K.
Import QjC.

Import QaZM.
Import QCx.

Import Qaq6.
Import QCS.
Import ReachReturning QWx.


Import Qtv.
Import QZh QsK QkW.
Import Qagg.
Import QgR.
Import Q8T QOL QeL.

Import QjN.
Import Qh1 QnL QO3 QTa.

Import QWY.
Import Qgk QuS.
Import QvX.
Import ReachKey QH1 QK6 QEI QCe QbV.
Import Qpq Qtg Qp3 Qty QeS.
Import QiB Qf9.
Import QvL QDr QpH.
Import Qzm Qagq.
Import Qww QajP Qas6 QDf.

Import Qa9i.
Import Qgb QwA.
Import Qvf QeN.
Import Qa9h QeK Qgx.
Import QQy.
Import QjR QkZ.


Import QuL Qb6.
Import Qamd QSV Qrq Qy8.


Import QAu Q9h.
Import QacW QV0 QyG.


Import QanJ QKi Qact Qau1 QiU QpV Qpd.
Import QbE Qa5 QAM Q5c Qer Qld.

Import QbaW Qbnh Qbni Qblu Qep QmV Qcz.

Import QZS Qnz.
Import Qbrm QuH Qawa QGB.



Import QvZ QaRT QaRa QvT BBCall QaLk QaV7 QapH Qbpn Qad5 QacG Qacm Qaam Q6W Qab2 Qbb9 QoE.


























Import QbgG.




Import QeZ Qde Qdv Qcg.
Import Qbk Qfz Qfj Qa0.
Import Qfa QfA QeA.
Import QcS Qef QdR Qda QcT.
Import Qdo.
Import QcF Qfl Qez Qe8 QfH QdB QfK.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qd5.
Import Qhh Qb0.
Import Qfd.



Import Q6o Q6c.


Import Qahb.




Import QdG Ql4.

Import QaeL Qabs Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD.
Import Qake.
Import Qit Qaff.
Import QcX Qcr QhH.





Import Q6T QuF QRY.
Import Qaf0 Qwf QbJ QeM.

Import Qyu Qwd.






Import Qaby QhV QpR.
Import QU9 Qarl QAg Qawj.

Import QfY QbbW Q2z.



Import QAY.
Import QaA3.
Import Qbo0 QbmZ QtZ Qbeg.
Import Qbo1 Qbo2 Qbo3 Qbo4.
Import Qa2R QaJ9.
Import Qa2S QaZN.
Import QaYF.
Import QC0.
Import Q9b.


Import Qjx QfE Qcu QfN QfW Qcs Qjk.

Import QfJ Qf4 Qhg QiA Qzl.
Import Qds Qpn Qfu.
Import Qfw Qtc.
Import Qtl.
Import Qx0.
Import QKr.
Import Q4A.

Import QEH.
Import QM5.
Import QabI.

Import Q3A Q1N.
Import Qage.

Import Qgr QlY.

Import QLe Qa6 QKg Qf8.
Import Qayj Q4B QawZ QaEW QYN.
Import QlA QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW Qi5 QZb.
Import QiH Qt2 Ql8 QyS Qfo.
Import Q0d Qre.
Import QtD.
Import QZ0 Q4i Qm3 Qa1.
Import Q4U.
Import QT8 QQk.
Import QUP.
Import QUX Q0v Qfe.

Import QaX.
Import Qgh.
Import QOO.
Import QnG Qdl.
Import Qabx QhY.
Import QeQ QpO QkX.
Import Q7j.
Import QaTG.
Import Qbc4.
Import Qrd QwK Qca QaK Qek Qbp Qay.
Import QH6 QiV.
Import QcW Qs4.
Import Qbj QFP QHl QkS Qyd.
Import QHd QGL QgS.
Import QfF Qel Qjp.
Import QHG.
Import QJ5 QwQ.
Import QrV.

Import QcY Qv5 QDt Qok.
Import QKw.
Import QLG.




Import QnH.




Import Qss.

Import QMk QMC.






Import QaHn.



Import Qc9.
Import QfC Qf1 Qcm QaS.
Import Qadg.
Import Qbnd.
Import Q57 QCy QKy Q9N.
Import QsA.



Import Qbb0 QUR QaEx QaoK QPB Q4a QVo Qbej QaU8 Qa0W Qa9n Qa0V QaMg Qble Qakf Q7v QagG Qahn QaeK Qadv.
Import Qaci.
Import Qa4x QbnI.



Import QkD QcB.






















Import Qadh Q8I.



Import QbH.

Import QdD.



Import Qb2.

Import Qb4.



Import QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0.
Import Q9m.
Import Q7R.


Import QCt.




Import QaeH.

Import Qrw.
Import Q36.

Import Qc1.

Import QBs.
Import QFq.





Import QjX.


Import QI9 QhW.
Import QKt QQZ.


Import Qba.

Import Qc8.
Import Qdm Qdh Qej.
Import Qir.

Import QanZ QaF7.


Import Qch Qeh.
Import QcR.
Import QhG QaU Qc2.
Import QcQ QcN.
Import QmU.
Import QbO QkR.
Import Qk0 QcA.
Import Qaho QaQt QaW4.

Import Qayz Qkm.
Import QiP QfD.
Import Qaep Qo8 QLi.
Import Qvm QNW QcP.
Import QOS QahH QZp.


Import Qbh8.

Import Qa6W.
Import Qa9D Qe6 QblR QaoD Qbcc Q5T.
Import QvR QbeC Qbdp.
Import Qafu.
Import Q8o Qh5 Qgn.

Import QvS Qkl.
Import Qxj.


Import Qa10.
Import QbnJ.
Import Q6n Qeq.
Import QaoX QaTH QdS.
Import QZg Qa01 QW2 QaXK Qeo QZc QJh Qae1 QaHp.
Import QWu Q9j Qabr Qagd QaF.
Import Qhz Qjb.
Import Qmn QacA.
Import QXc.

Import QO2 Qby Qt4 Qxf QbK QiM.
Import Qaiz.
Import Qiy QaA1.
Import QaFe QTv.
Import QWv QaMH QacV QatU Qaop.
Import QabH Qmc QaOZ.
Import Qajz.
Import Qag6 Qdw.
Import QbfI QOk.
Import QVs QA5 QQ8 Qaz0 QatK Qci.
Import QzA QAf.
Import QY3 QDD QhL.
Import QoL QcK QiX Qj4.
Import Qpf.
Import QlO Qah8 QVl QU4 Qdd QqC Qj5.
Import Qn1 QLP QpU Qq5 QM3 QMG QaH.

Import QgW Qbb5 Qagi Qa1O QD8 Qcf QKj QdX Qad4 Qakd.
Import QdN.
Import QgB Qmo.
Import Qgg QZK.
Import QdW Qdu Qs9 Qcc.
Import QaAK QVj QUz QeO.
Import Qa7V.
Import Qbv5 Qa3Y QbtH QkT.
Import Qa6F QbyT Qlo QAA.
Import Qbit Qwg Qeg QiD.
Import Qbw Qyb.



Import Q7n QuT Qns Qyc QpM QND Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov QAE QcU Qic QHV Qagy QhK QgA Qfc QdE Qkj Qbo QW8 QFx QhJ Qaq5 QeG Qcl QdH QaQ Qft Qaj Qai Qcx.
Import Qaeq Qar6.
Import QDL.
Import Qard QarN Q9P QdZ Qht Qcp QCM Qaz QQP Qawr Qast QP6 QFo QiN Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 QKV Qan1 QarO Qars QKA QsF Qama.

Import QV7 Qbv Qd1.
Import QMe QhN Qcv Qc5.


Import Qy2 Qb5 Qbn QaT Qcq QaO Qbb QuA QbX QoG.
Import QhA QeU QjS.

Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import QacU QaQ2 Qgt.
Import Qbgd Qamp.
Import Qao0 QtS Qj6 Qjn.
Import QrW.
Import QSP Qap1 Qpp.
Import QaiG.
Import Qbl Qbe.
Import Qbzp.
Import Q6t QaW.
Import QLQ QaLj QbZ Qahg.

Import Qdy QaZ.
Import Qbh Qa7 Qf0 Qaw QhD Qne QpF QpQ.
Import Qnc Qdb Qhj Qe7.
Import Qsi Qdc QDg.
Import QDY Qpy QbF.
Import Qao Qak QeV Qbr Qc0.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r ProtectedGlobal Qa2.
Import Qbi QbD Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m QRT QaP Qbz QaJ QkO QFs QaE.
Import QzB Qb3m Qa7c QD1 QtI QEM QjZ Qi9 QmN.
Import QN6.
Import QAV.
Import QakU Qajs Qagx QYx Qaio QDZ.
Import Q5V Qamv Qbg.
Import Qqw Qa3.
Import Qagl QaYZ QalT Qbc Q3u Q3N Qas.
Import Qbxi QaY0 Qalv QKu.
Import Qzv QcV QDi QaV Qm7 QVI.
Import Qag QNi QlG QaB QgM QmD.
Import Qjc.
Import QanF.
Import QNh QzN.
Import Qv2 QafN QNA Qu7 Qx2 Qqa Qj8 QaD.
Import Qbm.
Import Qim Qcj QbA Qap.
Import Qbx QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan QZ Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qa9 Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ QbM.
Import Q6U QuG QaR QaA QAh QYP QbC QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj.
Import QiI QaD Qge QlH.
Import Qjj.
Import QAh QMW.
Import Qk2.




Import QmF.
Import QakE Q8q QacD QyA Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QdR.


Import Qagx QaoE Qalv Q3N Qajs QadC QLQ Qtl QpO QkX Qiz Qaoe Qh3 QYV.
Import QTr.
Import QbW QPS.


Import Qe0 QcP.
Import Q8f Qix.

Import Q2C Qacp QajK Qkj.
Import QgW.
Import Qaei.
Import QaBm.
Import QaCI QakV QaLj Qahg.
Import Qazq QbPn QaGc QEY QXd QaY0.

Import QbHg QZr QbpW.


Import Qcj QbA.
Import Q7n QMe Qm9 Qes QhK QfG QfU Qy7 QRT QarL Qc5 Qd7 Qadw QbM QhJ QHM QHN.
Import QsF QazH.
Import Qaz3 Qaeq QaxU.
Import Qh5 QbC.
Import Qhj.
Import QaM QaiF.
Import Qmb ProtectedGlobal Qbt Qbu Qwe QjN.
Import Qa2 QaBx.
Import QFo.
Import Qqq QIJ Qbc QnG QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak.
Import Qti Qbs.
Import Qg7 QfZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QUT.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import QaA Qbb Qcq Qa9 QaG Qbm QaT.
Import QdL Qbf QaR.
Import QUd QOr QpP Qjh QOx.
Import Qd4 QlY QfL Qli.
Import QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r.
Import Q0c Q5b.
Import Qaat QkA.
Import Qds QcD Qe2 Qc9 QaI.

Import Qhy.
Import QjW QaO Qco.

Import Q62 QauH QKu.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe QlZ QX5 Qau.
Import Qaog Qauq Qzv Q6t.
Import QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qac Qbg.
Import Qat7 QpM Qqv QAV Qah Qce Qdk QbV QXc.
Import Qaur QEc Qcd QNi QcV.
Import Q6G QasV QagN QasM Qao1.
Import QaED QaDy QaDP QaDQ QfC.
Import Qamc.
Import Qav Qdw Qfk QbL Qa0 Qbz QaAz.
Import QalC QaZ QauX.
Import Qayo QRv QDa QbB Qch QaU Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr.
Import QaDq QaCF.
Import QaEE QaEF QaDN QEa QDJ QaD9 Qdq QiM QdF QaC4 QAm Qwt QlG Qom Qj6 QtS.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ Qcr QU QY.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.
Import Qat8 QaEd QaDw QaDx.

Import QaFh Qwt QaE3 QaDv QaDu QMr QaCm QaEc QaCl QaEC Qavw Qays.
Import QNi QgM Qcd QVI.
Import Qmy QhU QmD Qk2 Qe0.
Import QarM Qbm QaI Qaqq Qm7.
Import Qbi Qis.

Import QbR Qba Qby QcG.
Import Qamc QahX QSP QKu Qacp QaAT Qzv QagN QrW QJn Qf8 QaD QeH Qau Qaz Qb4 Qct Qa6 Qas.
Import QaEe.
Import Qw0 QiM Qdo Qez QbB.
Import QaK.
Import Qnf Q93 Qcw Qd9 Qa3 QdP.
Import QLQ Qtr Qavy Qqw.
Import Qagk QaC QTF Qol Qro.
Import QbG Q6t Qaxu Qch QaU QEY QaAm.
Import QlG.
Import QaBm Qay6 QEc QTr QPS.
Import QaG QaA QaT QaO Qb5 Qbn QbC.
Import Qat9 QcM QcF Qc8 Qdq Qbk Qs2.
Import QaiH QarP Qad6 Q6G QQN Qcr QOx Qcj QbA Qix.
Import QDi QbI Qar QcV Qa4 Qdk.
Import Qfv.
Import Q62 Qbf.
Import QsF Qiu QbM QX5 Qdl QaM.
Import Qwe Qdf Qh2 Qf2.
Import Qhj.
Import QaP Qa0Z QjN.
Import QaB QbL Qi3 QbT.
Import QaJV QaiF QYx.
Import Qaei Qakl.
Import QaCI Qa3g.
Import Qa4y QadC QOr.
Import Qaop QcT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qavj QaHo QaEX Qal7 QaFQ.
Import QeK QoD Qbs Qgh.
Import QFo Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qbx Qa9 QZ QbU Qab Qaj QN5.
Import Qqv Q7V Qbe Qac QMe Qbg Qajc Qvc Qadw Qam.
Import Qcp Qbr QfT QwC.
Import Qafw.
Import QkO QrV QcY Qv5 Qbv QaV QJ Qaf Qao Qah Qce QaL QdW QeV.
Import QN QU QhP.
Import Qag Qcv QT.
Import ProtectedGlobal.
Import QaY QcW Qap QaX QaJ QY.
Import Qavz QQP Q8g Qd7 Qa2.
Import Qcu QqG QbO Qlb Qf1 QfC QcI QaS Qdg.
Import QaN QG Qty QiB Qf9 Qdw QcA Qax Qc5 QaW Qaa Qae Qad.
Import QaGc QXd.
Import HostMemory.
Import QaDO QaPX QaPW Qbj Qcy QsD Qnv QeV QpD.
Import QaGW Qbr QdX QOM.
Import QqR.
Import QG0 QaY QaP QaF Qgk Qf2 QaC QbN QaX Qdr QcE QaB.
Import QaSg QD7 Qh2 QtJ.
Import QaSU QnG QnH QcJ.
Import QO4 QaDg QaES Qa2 QA2 Qak QaJ.

Import QaWA.
Import Qrn QAm QDR QtR QMr QhD Qdl.


Import Qagw QOh Qfk Qdw QbL QlM QqO QEg Qd9 QaNo.


Import QgM.

Import QbP Qm1 Qgb.
Import Qd6 Qet QRW QHj Qxl Qon Qjf Qb8 QhS QbQ Qxp Qer QjM QB3 QBq Qkp.
Import QfY QacX.
Import QrT.
Import Qaab.
Import QsU.

Import Qalu QhX.
Import QadR.
Import QakV QIq.

Import QTq QayR QhK QfG Qfn.
Import QaBa Qax6 QauS Qmy Qacp QmF QON QjS Qix QPS.
Import Qzv QKu Qiu.
Import QaR.
Import QHy Qe0 Qra.
Import QaA2 Qaja QFL QaG QnD Qcd QAu Qk2 QVm Q80.
Import QaBw QzM Qjo Qbf.
Import Qaqz QeE Qcj QbA Qjh QX0 Qh5 Qap.

Import QD2 QqY Qrc Qc4 Qem QeU Qnn Qbx Qa9 Qbm Qcq Qbn QaO Qb5 QcV Qar Qaq Qaz Qas QbX QaI Qac.
Import QiI QdJ QasK QgC QbM QhA QrB.
Import QPk QgA QlC Qa4.
Import QHU Q78 Qm8 Qtn QaHW QWI QKr Qui QDw.
Import QlY QbT.
Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QdR QaT.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QaiX QOx QdU QNj QbW.
Import QauH Qaus.
Import QaiH.
Import Q62.
Import Qaxt.
Import QYO QaDl.
Import QjW.
Import QUd QaEh QaBE Q39 Qf8.
Import Qaow QaPn QdV.
Import QUA.
Import Qdq Q6G QasV QagN QasM Qao1.
Import QaGb Qajc Qvc Qom Qwt Qcu.
Import QaDz.
Import Qqj Qbc.
Import QBK QMN QAc ProtectedGlobal QeM.
Import QaMj Qamc Qm7 QVI Qav Qfo.
Import QatX Qat8 QaiG QSP QYx Qa3 QrW Q6t.


Import QtD QCi QbY Qg0.
Import QBp Qawk QjH Qjr Qdv.
Import Ql7 QFT QCv Qaq7 QaDk.


Import Q8g QFo.
Import Qwb QvF Qpr QpX QpR Qfa Qmv.
Import QiO.
Import Qjk QaGc QPq.
Import QaNV.
Import Qty Qvl.
Import Qpq.
Import Q3z Qw3 Qee Qff Qa0 Qpp QtS.


Import QiN Qi9 Qaz0 QfU QZ.
Import Qxf Qcl Qqv QacV Qj6.

Import QbB QaU Qch Qbt Qrv Qat QU Qbk QbJ.
Import Qayy QaxO QBt QBn QbK Qei Q0y Qxi Qa8 QanT.
Import Qww QCb Qci.


Import QaHZ.
Import QjC QU4 Qdd QqB QdH QiB Qiq Qj5.
Import QVl Qmc QabH Qfc.
Import Qain QQP.
Import QaJP Qxk.
Import QA8 QyS QcI Qdg.

Import QcG Qd8 QcL.
Import QhN Qcv Qbe QbU Qd1 Qbv Qag Qbw Qjb.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import QY Qct Qby QaQ Qavj QTv Qez Qba QhV Qss QO2 Qt4 Qdy.
Import Qev Qx0.
Import Qlj QN9 Qcn QcX Qmd Qcm QaN QaS Qfl QT Qbi Qab Qan Qdj QaAf QAY.
Import Qaiz.
Import QbG Qfs QaM QaI8 Qax.
Import QakR.
Import QvL Qcp Qah QajP Qtg Qau Qaj QaL QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qaa QN Qad QaV QG Qam QfN QaI9 QaMh Qae QfW.
Import QaLi QV8 Qau7 Qavr Qs1 Qaw.
Import QaMk.

Import Qap.
Import QaPo Qs1.
Import QaNq QaNW.
Import QY4 QTq QapZ QON Qdp QaA QbC Qas QtD Qa9 QaO Qbb QaT QZ Qaq QaI.
Import Qama QwC Qh3 Qch Qt4.
Import Qdu QdW Q33 Qid.

Import Qaow QafO QcT QfT.
Import Q9P Qcp Qd1 Qbv Qbe Qcv Qac Qbr QaV QhN QQ QG Qaf Qab Qbo Qad QcU QaR QbM QU QN QT Qat QQP Qajc Qvc QFo Qd7 Qa2 ProtectedGlobal QtS Qc5.
Import QaDV QaGg.
Import QaKK Q7V.
Import QMe.
Import QaNr.
Import Q77 Qae QyN Qak Qbi QnN QaX Qt1 Qax Qzm Qyg.
Import QJ Qaa Qao Qdc Qah QY QaP Qbw Qam QbL QbU.
Import QaY1 QaRY QXd QBF QgM.
Import Qag QaC QaY Qol Qiu QaW QlG.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qba9 Qa4z QtS QakV Qa4h QaY1 Qam QlG.


Import QcT QfT Qpn QfJ Qdk Qfu QkX Qc9 QpO QBA Qax QVI Qjb Qdu Qag QbU QaV.
Import Qax7 Qaow Ql2 Qtl Qjh Qaqz.
Import QrW QO6 Qom QaIH.
Import Qa3.
Import Qm9 Qes Qfn.
Import QaY0 Q62 QOr.
Import Q5V QXd.
Import Qazq Qagk.
Import QbB.
Import QaFH Qamv QalT QMe QaW.

Import QaJV.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import QOE Qbs QgW QVu QnG Qbc QC3 QaI QaJ.
Import Qa0 Qff Qee Q3z QbY Qw3 Qrn QaL QazG Qar Qa4 Qbf Qcd QeE QbA.
Import QoF.
Import QbM.
Import QaIR Q58 Qiu.
Import QG QT QN QJ Qaf Qaa QQ Qap Qld QaFD QIP Qcw QbN Qav Qwe Qei.
Import Q7W.
Import Q4O Q5R QaLO Qbo Qac QY Qoj QU Qab Qae Qad QZ QaKD.
Import Parameters.

Import QgJ QzA.
Import Qa0e QaPd.
Import QfO.
Import QaKK QaDV.
Import QhX Q81 QcU Qac2.
Import QBS QRV QWm Qaah QTq Qic QabZ QDp QCT QrE Qdp.
Import QW1 Qei QAy QT9 Qbo.
Import QaVg.
Import Qajd Qac0.
Import QaLh Qax6.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QXn Qab.
Import QdL QmF Qfn QOr.
Import QaIn Qagv Qk2.
Import QaiC QaV3 QON Qmy.
Import Qaqz QaXZ QayR Ql2.
Import Qaow.
Import QaEh.
Import QaMf.
Import QaX0 Qax7.
Import QQ QaI QcD QWF Qaf QfI QT QN QFe Qbd QU QY.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav.
Import QazD Qbs QcE QKy QaM QaZ.
Import Qq8 QaD QZ QaJ.
Import Qkp QyX.
Import QrK QaC.
Import Qe4 QfZ QnG Qasf Qad Qik Qdl QaK7.

Import Qge Q8d QbD.
Import Qay2 Qc0.
Import QdI Qh5.
Import QaCk QeE Qcd QF6.
Import Qie Q83.
Import QWd QIr.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw.
Import QafO.
Import Qd1.
Import QhN.
Import QaGg Q7V QMe QaW.
Import list rich_list.
Import QvK Qh7 QbD Qzm Qvl Qpl.
Import QaDV QaKK QaGg.
Import QaRY.

Import QlG.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaNp QaS9 QaRP Qjb QVI.
Import QaTa QIP Q58.
Import Qao.
Import QXc.
Import QrW Q6n Qss Qoh.
Import Qadn QEg.
Import Qax Qan QG.
Import Qbi Qjr QbY Qau QhQ Qpq Qjv.
Import Qiq QcL Qai Qaw QbG Qct Qf9.
Import QaXT QaGX Q2p.
Import QaB QT QU QZ QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qam Qav QbU Qae.
Import QN.
Import QawJ.
Import Qa2 QbL QaP.
Import QaLX Qbo.
Import QaYK QaOI.

Import Qa8E Qa5P QaRf Q5V QaFH QdP.
Import Qazq Qagk Qcr.
Import Qbcp Qa0f Qa5O Qbba Qa4z.
Import FunctionalExtensionality PropExtensionality.
Import Qa5O.

Import QbeB QaK5 QdH Qadh QhK.
Import QbK QfD QAf Q2J Qvm Qai Qaw Qjm QA5 QdE Qft QZK QiX QbF QcQ QDD QaQ QbD QmU QdW.
Import Qap QgB.
Import QCG Qzu.
Import Qlj Qdj.
Import QbeC Qfc Qjk.
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh.
Import Qaat Qrw.
Import QbhF QdT.
Import QnZ QbqV.
Import Qak.
Import Qbc QSJ QSK QXD Qfk QCs Qat Qmo Qc2 QbN.
Import QIJ Qa71 Qa6B QaC QaY.
Import QbbU QaGs QaB Qp5 Q0c QLh.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QaaL Qab QbaL.
Import Qdy Qcp QGp Q16.
Import QKr Qev Qaj9.
Import Qir QiH.
Import QaoJ QjW.
Import Qck Qfy QYX Qbn Qb5 QaA.
Import QbdC QKu.

Import Qbcb Qs2 Qb4 Qez Qc8 Qao QcI Qdg Qa02 Qa03 Qau Qaj.
Import Qbb Qaz.
Import QbR QT Qah QaU Qba QaD Qbk QQ Qaf QJ Qfj QaS QbG QbWK QbB Qaa QN QG Qym Qby QcG Qc0 Qam Qav Qae.
Import QaNr QdI QcU QaTa QaRP QbC QW1 Qix QIq QhX QaCk Qdp QaG QaL.
Import QJn Qht QeH QaGc.

Import QvS.
Import QbnJ.

Import Qbxi.
Import QSd QT9 QcD QbX QaT QaO QdR Qbm QaI Qar Qbx Qbo Qad QZ Qcq QY QU Qac.
Import QbpW QzB QiP Qa7c.
Import QbHg QZr.
Import QbPo QrE.

Import QbPp Qbz8 QaTj QZB Qaiq.
Import QckS QaB0 QYT.
Open Scope N_scope.


 
Theorem Yk8j input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YjiV(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(Yn _ _ _ _ _ _ Rp(Ybiy p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(Yn _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached YaX en Ycy(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in *.
assert(Same:Yx call=Yx p)by exact(eq_trans(Ydrf en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YFv _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)),(YFv _ _ _ _ AtP);reflexivity).
destruct Sc as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & fence & first & owns & S & Ix & B88 & Pk & Cover & Opk & BsA & ArrF & Jp & StP & RdP & JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yyt p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call child 112 msg ActC(Yca call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yj;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:Ysb call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr & L & Hh & A & B).
exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=Ydq raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(Yebr call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written & second & stop2 & head & last & te & ben & auths & count & r2 & CutBody).
pose proof CutBody as(H & Base & Order & St & New & Sg & Fg & Site & Ev & Good & Clock & End & _ & _ & _ & _ & Wh & Sh & _).
assert(Pcall:YtO call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(Ycwb s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh & aa & Hh & Alh & Limh & _).
pose proof(YdMZ call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start Ygk head)by exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)Site).
destruct(YaTl call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(YaTm written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base
(Yacg head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pcall)as(hpR & _ & _ & _ & HR & _ & _ & _ & _ & _ & MsgR & TopR & _).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yo in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(Yem7 input ctxt s0 k call D(Yn _ _ _ _ _ _ Ren Rcall))as(st & bsF & wsF & Vst & FromSt & Room & Sp & Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Ykg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw & _ & _ & _ & Hw & _ & _ & W1 & W2 & W3 & W4 & W5 & _).
pose proof(Yl8 _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YDb p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9 & os9 & fs9 & wr9 & Hc9 & Alc9 & Limc9 & BsTx9 & TxF9 & FM9 & MF9 & FH9 & Gbs9 & Gts9 & _ & _ & _ & _ & _ & Bounds9).
destruct(YCZ input ctxt s0 k st Ycy call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0 & KL9 & LT9 & Jst9).
assert(KeepJ:forall key p0 u0,Y3l key ->reached Yec st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yam _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK & CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yy)by lia.
pose proof(YlI bs BsH9)as KLo.
destruct(YBd start st M(Yad _ _ _ D)Vst)as(buf09 & actual9 & stop09 & (Gj9 & _ & Cap9 & _) & _).
assert(JNames:forall hs,lreach Ygk head YiC hs ->forall p0 u,reached YiC hs p0 u ->Ybt u log).
{ intros hs LexH p0 u R0.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ FromSt Site)(Yac _ _ _ _ LexH))R0)as Full.
unfold Ybt;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(Yl8 _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YR,Yag,Yda,Ybp,journal_output_regions,YJu,YaLq;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YH).
{ apply Cover;unfold YR,Yag,Yda,Ybp,journal_output_regions,YJu,YaLq;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_ & _ & KW).
destruct(Bounds9 _ _ OwnLog)as(_ & _ & JWl).
assert(KHi:w2n(YE bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yc2n start p(proj1 M)AtP)as(o0 & ls0 & rt0 & child0 & t0 & m0 & Ro & Enter0 & Run0 & Ep & _).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y1z input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_ & Lay0).
pose proof Lay0 as(_ & Ev0 & _).
pose proof Act as Act0;unfold YD in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(YaBP input ctxt s0 k st D Vst)as(bs0 & nib & Gb & Gn & RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys Yec st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yec st p0 u ->FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yy).
{ pose proof(proj1(Keys _ _(Yn _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq & os0 & fs0 & ws0 & Hq & Alq & Limq & BsTx & TxF & FM & MF & FH & Gbs & _).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA u msg) /\
Yh0 u written second /\forall a,watch a ->memory u a=memory head a) /\
YtO u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child /\storage_before u tx fence /\Yc4 u tx).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:YZ x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Y73 _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached Ygk head q u ->YD u child).
{ intros q u Rq;pose proof(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(Yn _ _ _ _ _ _ Site Rq)))as G0.
unfold YD;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YDb call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GtsH & _);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:Yc4 call tx)by exact(Yfgd p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:Yc4 head tx).
{ pose proof Fg as(_ & DomH & BeH & (hp0 & top0 & Hp0 & Ht0 & Le0) & KeepH).
pose proof(Yl8 _ hp0 written Hp0 H)as E0;subst hp0.
apply(YGS call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Yacg head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0 & aa0 & Hh0 & Alh0 & Limh0 & _).
assert(SubA:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(YgZN head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(Yg3J input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)
D Rhead Vst(Yn _ _ _ _ _ _ FromSt Site)Ren E Lay(Yn _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH
(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)
OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_ & Plast & _).
exact(Ycwb last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QaCP.

Module QbKE.
Import QrE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QOS QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx.
Import Qann QaOJ.
Import QaPp Qwk QLu QEd QET Qe3 Qb2 Qly.
Import QQ0 Qiu QaFB QaJL QaHX.
Import QaLK QaAj QQL QaN6.
Import Qamq.
Import QPk QD6 QNW Qew QaD.
Import QbPu Qn7 QaLp.
Import QbrY QmN.
Import QaEi QMq QaR.
Import QD2 QDw QqY Qrc QdU Qc4 QeU Qnn QfW QfN Qcs Qan Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz QZ QaI Qcp QaL.

Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qc1 Qam QaW QbN QaB.
Import Qn0.
Import Qann QLu.

Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QakZ Qame.
Import QQ0 Q3r Qsw QgJ QbX Qas Qem Qan Qad Qde QG QJ Qa8 Qbt QeK Qaa Qaw QaN Qai QbM QU QN QT QQ Qaj Qaf Qab.
Import Qew QOS.
Import QEz Qiu Qamq Qae.
Import QrE QgA QcP QaA.
Import QmN QY.
Import QMq.
Import QNW QD6.
Import QbYU QbYV Qb4p.
Import QckT Qjh.
Import QiK Qb7 Qck.
Import words.
Import asm.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci QeK Qao.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL QaX Qaw QkP QOu Quu.
Import QaZ Qbz.
Import Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import QNF Qwk QiK QWl.
Import QcvW Qb4q QaaC.
Import QabJ QaeQ.
Import Qarf QasX QamM.
Import QatC Qae8 QaU Qax Qkb Qbk.
Import QasY QasZ.
Import QbHi.
Import QckW QaR0 QaRZ QaQE QaPq QaMX Qnx QnV Qiu QaFA.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR Qly QSi.
Import Q9G QSd QgF Qah QeH Qba QjX Qafk.

Import QagZ.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame.


Import Qamq.
Import Qasj QpZ Qae9 QasB QQn QL1 Qmb Qb0 Qan4 QarT.
Import QJe QaSE QaRg QaR1 QZ3.
Import Qcx QaEa QaQG.
Import QNW.
Import QaJk QaRh.
Import QaLp Qn7 QSO QP3.
Import QbrY.
Import Qcv1 QaQF QRh QasC.
Import Qc5R QckX.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YhA first bo arr pl rows n bs ws u ->YhA first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
forall sc,reached QG.entry_call start Ydd sc ->lower<=clock sc ->
YYW start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152 /\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(YdxZ input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QbKE.

Module Qtp.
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
Definition YaQS {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
YnG first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
YTn first(w2n data+128) /\w2n bo+88<=w2n rcs /\
w2n rcs+w2n count*16+16<=w2n logs /\w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n arr /\
w2n arr+128<=w2n stable /\w2n stable+24<=w2n data /\
YfF first logs logdata 0 16 /\YfF first stable data 0 16 /\
YhmQ first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem YamT input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
Yl first=Yl b ->YbO first bo arr pl rows n bs ws ->
YaQS first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yjcj input ctxt s0 k sys lower D Sys Cut U P)
as(b' & out & rcs & req & count & logs & logdata & stable & data & At' & _ & Space & Size &
Head & End & Stable & Data & Fields & Installed & Lw & Sw).
assert(b'=b)by(exact(YfZ start b' b(proj1 M)At' At));subst b'.
assert(F:YnG first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(YnG(Yl first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YTn first(w2n data+128)).
{ change(YTn(Yl first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:YfF first logs logdata 0 16).
{ change(YfF(Yl first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:YfF first stable data 0 16).
{ change(YfF(Yl first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
destruct(Yawg input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub & rr & cnt & _ & _ & _ & Bs & _ & _ & Miss).
destruct(proj1(proj2(proj2 F)))as(hp & H & Fit & Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(YkqF first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qtp.

Module QSY.
Import Base.
Import panSem.
Import QY QMq Qac QHF.
Lemma YaPv {F}(s t:state 64 F)bs tx msg fence first:
Yl t=Yl s ->YMo s bs tx msg fence first ->YMo t bs tx msg fence first.
Proof.
intros Frame(sender & regions & Cell & Query & Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)Cell).
- exact(conj Query(Yui s t bs tx msg fence first regions Frame Tables)).
Qed.
End QSY.

Module QSw.
Import Base Classical.
Import words.
Import panSem.
Import Qbo QmN QY QZ.
Open Scope N_scope.
Definition YO6(msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma Ydtp {F}(s t:state 64 F)msg te:
Yg4 s msg te ->
(forall a,YO6 msg te a ->memory t a=memory s a) ->
Yg4 t msg te.
Proof.
intros(Cap & Gap & Link & Zero)Keep;split;[exact Cap|split;[exact Gap|split]];
unfold Yj in *;rewrite Keep;auto;unfold YO6;auto.
Qed.

Lemma YihA {F}(site route:state 64 F)ls msg te packet stop:
(Yj site msg 24=Word(n2w 0) ->Yg4 site msg te) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->Yg4 route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yj in Zero;rewrite Older in Zero by(rewrite Yq by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_ & Gap & _).
apply(Ydtp site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yq by lia;lia.
Qed.

Lemma YaNL {F}(s:state 64 F)msg te a:
Yg4 s msg te ->YO6 msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros(Cap & Gap & _) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition Yavn {F}(s:state 64 F)msg te:=
Yg4 s msg te /\Yj s msg 104=Word(n2w 0).

Lemma YbF4 {F}(s t:state 64 F)msg te:
Yavn s msg te ->
(forall a,YO6 msg te a ->memory t a=memory s a) ->Yavn t msg te.
Proof.
intros(E & Code)Keep;split;[exact(Ydtp s t msg te E Keep)|].
unfold Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QSw.

Module QMJ.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qiu QD6 QcP Qcb Qar Qbx Qad QY QZ Qdp Qaq Qbo QaR Qh5 QbC QU Qae.
Open Scope N_scope.

Definition YafA {F}(s:state 64 F)bs tx msg fence first owns :=
exists key(extra:word 64->N->Prop),Yj s msg 32=Word key /\
YZ s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb5 20(fun b len=>owns b len \/extra b len)key.

Theorem YkJJ {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->Y7s s bs tx fence ->YaqF s msg msg ->
YaR s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->YafA t bs tx msg fence first(Yag owns packet stop).
Proof.
intros Low(cold & added & Cb & Ct & Cready) (_ & key & lo & hi & hp & warm & Cell & H & _ & _ & Lo & Size & End & Query & Cw & Separated)
Tables Frame Growth.
destruct Tables as(h & os & fs & ws & P & Al & Max & Bl & Tx & Fence & After & Bound & Bs & Ts & B & T & W & Group & ND & Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
assert(Cold:os=cold).
{ apply(Yt9 s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(Yt9 s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(Yt9 s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo /\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaR s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Yc1 s fence r d size(Cready r C)Seg);unfold YS;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as <-.
pose proof(YaKa s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yag owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yj in *;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+ apply(Yd4 t bs tx msg fence first(Yag wide hp stop)final);[unfold final,Yag,wide;tauto|now apply YAW].
+ destruct Query as(Fit & Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QJX QafO QjZ QJ Qaf QT QN QbL QsS Qab.
Definition Y0W {F}(s:state 64 F)bs tx msg fence first owns :=
Ya3J s bs tx msg fence first owns /\
forall key,Ya s(strlit "addr")key ->Yj s msg 32=Word key.

Lemma YiqC {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=Yi ->Ya s(strlit "msg")msg ->YafA s bs tx msg fence first owns ->
QJ.entry_call s(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt ->
Y0W(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key & extra & Cell & Rows & Query)(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(w & -> & Local & _).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(YJb s(strlit "msg")32 w Read)as(ptr & Named & Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as <-;rewrite Cell in Value;injection Value as <-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as <-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h & os & fs & ws & Hp & Al & Max & _).
exact(YEO s(set_locals ls(dec_clock s))bs tx msg fence first h h _
Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.


Theorem Yamz {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:
code route=Yi ->owns bs 80 ->Y7s site bs tx fence ->
YaR site bs tx msg fence first owns ->
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YaqF site msg msg) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
forall loc rt,QJ.entry_call route(strlit "account_deployable")YI9(Yh guestFn_account_deployable)loc rt ->
Y0W(set_locals loc(dec_clock route))bs tx msg fence first(Yag owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yj in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yq by(pose proof(w2n_lt packet);lia);lia).
unfold Yj in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Bl & Tx & Mt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bs 80 Bs).
exact(YiqC route bs tx msg fence first _ loc rt C Named
(YkJJ site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.

Import QrE QBS.



Import Qac Qag.
Lemma YaNf {F}(s t:state 64 F)bs tx msg fence first owns:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YafA s bs tx msg fence first owns ->YafA t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key & extra & Field & Gr & Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h & os & fs & ws & H & A & Max & _).
exists key,extra;split;[unfold Yj;rewrite Mem;exact Field|split;[|exact Query]].
refine(YEO s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yo;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition YdpJ {F}(s:state 64 F)bs tx msg fence first owns:=
YuE s tx fence /\YafA s bs tx msg fence first owns.
Lemma YihU {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->YdpJ s bs tx msg fence first owns ->YdpJ t bs tx msg fence first owns.
Proof.
intros E(S & K);split;[change(YuE(Yl t)tx fence);now rewrite E|].
exact(YaNf s t bs tx msg fence first owns(f_equal(@Yx F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.

Import QSw QmN.
Lemma YaUr {F}(site route:state 64 F)ls ptr msg te packet stop:
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YaqF site msg msg) ->
(Yj site msg 24=Word(n2w 0) ->Yg4 site msg te) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->Yavn route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(YihA site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QMJ.

Module QOH.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qiu QY QZ Qbo.
Open Scope N_scope.

Definition Yyg {F}(s:state 64 F)msg :=
forall key,Yj s msg 32=Word key ->aligned 3 key=true /\w2n msg+176<=w2n key.

Lemma YKz {F}(s t:state 64 F)msg:
Yj t msg 32=Yj s msg 32 ->
Yyg s msg ->Yyg t msg.
Proof. intros Eq Before key At;apply Before;now rewrite <-Eq. Qed.

Lemma YaAv {F}(site route:state 64 F)ls ptr msg packet stop:
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YaqF site msg msg) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->Yyg route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_ & k & lo & hi & hp & warm & Cell & H & Al & Floor & _).
apply(YKz site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as <-;auto.
Qed.
End QOH.

Module QaCp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QajW QcQ QJ Qbv Qac Qbr QaV Qaf QaE QQ QG Qaa QT QN QU Qab.
Open Scope N_scope.
Definition Yaqw:exp 64:=Var Local(strlit "child").
Definition YbXI:=match Yiv with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition Yak3:=YsS(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yiv=
Seq(If YbXI
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev Yaqw)
(Dec(strlit "err")One(Const(n2w 0))
(Seq YCa(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return Yaqw))))))panLang.Skip)
(Seq Yak3(panLang.Return Yaqw)).
Proof. reflexivity. Qed.

Local Opaque evaluate Yiv YCa.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YbkE(before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaU r ->after t.
Lemma scoped_seq A B C p q:YbkE A B p ->(forall s,B s ->C s) ->YbkE B C q ->YbkE A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as <- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,Yl t=Yl s ->C s ->C t) ->
YbkE B C q ->YbkE A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as <- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma Yk3l A B g p q:YbkE A B p ->YbkE A B q ->YbkE A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma Yg2t(A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
YbkE A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s /\Ya s(strlit "child")frame /\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s /\YD s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s /\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YCa s ->active s ->Ya s(strlit "msg")message ->
evaluate(YCa,s)=(r,t) ->YaU r ->active t.
Hypothesis restore:YdX root start P Yak3.

Lemma return_child_keeps_P:YdX root start P(panLang.Return Yaqw).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _ <-;
match goal with |-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem YdMc:YbkE named P Yiv.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply Yk3l.
- apply(scoped_decl named named P);[|exact same|].
+ intros s v(Ps & Name & Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in *;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+ apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
* apply Yg2t;intros s v At(Ps & Name & Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as <-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YD;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps & Ev) & Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A & Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply Yg2t;intros s v At(Ps & _)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps & _)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact Ps.
Qed.
End Scope.
End QaCp.

Module QaFI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajW QaCp QA9 QaM QjN QcQ Qdy QDD Qft QanS Qde QMe Qd1 Qbv Qag Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbr QCx QaV Qap QbK Qad Qae Qbo QN QT QU Qam QaW QbD QpH QqR Qbt Qat QaQ.
Import QT9 QrE QjK QjZ Qiu Qarq QbL QZ QY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaMb:=Seq(YsS(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(YsS(strlit "increment_nonce")[Var Local(strlit "target")])YeY).
Local Abbreviation clear:= (YsS(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YaMb)).
Lemma YfuY {F} mark target(u s:state 64 F)key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma YfMi {F} mark target(u s:state 64 F)key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem Yamr {F}(en site:state 64 F)msg tx fence:
mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->
caller_path(Yoz(strlit "process_message"))YeY site creation_body en ->
exists z,reached creation_body en YaMb z /\
caller_path(Yoz(strlit "process_message"))YeY site YaMb z /\
Yx z=Yx en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=Yoz(strlit "process_message"))in *.
destruct(YfuY mk YeY site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)
as(p & ls & rt & value & mid & (vs & Args & Look & Tick) & Snap & Step & DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(YbP 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v /\One=shape_of v /\caller_path mk YeY site(Seq clear YaMb)(set_var(strlit "target")v d)).
{ exact(YfMi _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(Ye4 v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en(Seq clear YaMb)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qiu.Yyr _ _ mk YeY site _ _ caller Rc SeqPath eq_refl)as(z & Clear & Rest & Rz).
destruct(Y35 caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YDb en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YQn(set_locals env(dec_clock caller))fin v Md(YabG _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YJb d(strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaFI.

Module Qcv2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QBS Qaah QbCU QRV QTq QcU QaR Qh5 Qic QaA Qaq QaT QaO Qar Qcq Qbm Qav QdV QaB QaI Qat QafO QT QN QG QQ Qab Qac Qaf QU Qas QbC QY QZ Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YfJb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
Ya3J s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(YuE s tx fence ->YuE t tx fence) /\reg t /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(YdR 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(YdR 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply YoG in Tail;subst t.
destruct(YkP s mid 56 "addr" tx(Yv stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yv stored)).
{ change(Yj(Yl en)tx 56=Word(Yv stored));rewrite Entry;exact(proj2 Slot). }
destruct(Yc49 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec(Yv stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me
(YfV s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr & Catalog) & Words).
split.
{ intro Old.
assert(Seed:YuE en tx fence).
{ change(YuE(Yl en)tx fence);now rewrite Entry. }
assert(G:YZ en bs tx msg fence first wide).
{ exact(proj1(YfV s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yj fin tx off=Yj en tx off).
{ intros off Hi;unfold Yj;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0 & os & fs & ws0 & _ & _ & _ & _ & Fit & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
change(YuE(Yl mid)tx fence);rewrite Exit;split.
- exact(YbE5 en fin bs tx msg fence first wide false spec(Yv stored)
key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(YiiS en fin bs tx msg fence first wide false spec(Yv stored)
key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(YfV fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(Yd4 fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End Qcv2.

Module Qa9S.
Import QY Qiu.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaFI QrE QajW QaCp QA9 QaM QjN QcQ Qdy QDD Qft QanS Qde QMe Qd1 Qbv Qag Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbr QCx QaV Qap QbK Qad Qae Qbo QN QT QU Qam QaW QbD QpH QqR Qbt Qat QaQ.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Yoz(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yiv).
Proof. reflexivity. Qed.
Lemma Ydvn {F}(s:state 64 F)p ls rt msg:
code s=Yi ->Ya s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg(vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses(M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:Yhq entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YJ q(strlit "state_restore")args ->YcC root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YJ q(strlit "create_finish")args ->
reached root entry q s ->P s ->QaE.YD s child ->YG child ->
QJ.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Hypothesis placed:forall s t fr,reached root entry Ycl s ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YG fr.
Local Opaque evaluate Yi Yiv YCa.

Lemma Yidn args:YdX root entry P(YsS(strlit "state_restore")args).
Proof.
refine(YZN root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[YsS YeM local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(YsS(strlit "increment_nonce")[Var Local(strlit "target")])YeY).
Theorem YgDm msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t /\Q t) ->
(forall s t,reached root entry(YsS(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(YsS(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(Yoz(strlit "process_message"))YeY s root entry ->
reached root entry YeY s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(Ycl,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(YgP _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(Yamr entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qiu.Yyr root entry _ YeY s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm & Key).
destruct(Qiu.Yyr root entry _ YeY s _ YeY marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qarq.YTA _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(Yjy _ _ _ _ _ Path _ _ Eval)as(u & U & Close);rewrite Run in U;injection U as <-.
destruct(YPO _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(YYy _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YCa x ->
P x /\QaE.YD x fr ->Ya x(strlit "msg")msg ->
evaluate(YCa,x)=(r,out) ->YaU r ->P out /\QaE.YD out fr).
{ apply Yj94;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> & Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(Ydvn u p ls0 rt0 msg(YN _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YdMc root entry P fr msg M same ev_write Catch(Yidn[Var Local(strlit "snapshot")])
en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End Qa9S.

Module Qb4r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcU QaR Qbo Qad QbM Qab QQ QG.
Open Scope N_scope.

 
Theorem YkDx {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybr(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(YgJ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End Qb4r.

Module QbrZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QajW QU QrE Qa9S QcU Qic QaR QbK Qau Qai QA5 QQ QG QcQ Qad QJ Qbv Qag Qac Qab Qaa QaW Qaf Qao Qc5 Qb4r Qbo QaV QT QN Qap Qae.
Import QBS QaNp Qaq QY.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Ygsi f:=forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YuE en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z /\forall a,watch a ->memory z a=memory en a.
Definition YcY2:=forall en z v,reached body entry(Yh guestFn_get_account)en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YuE en tx fence ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->YuE z tx fence /\ reg z /\forall a,watch a ->memory z a=memory en a.
Definition YeLB(Q:state 64 F->Prop):=let f:=Yh guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YuE en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z /\reg z /\forall a,watch a ->memory z a=memory en a.
Theorem YkDS(Q:state 64 F->Prop):
(forall s t,Yl t=Yl s -> Q s -> Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->YuE entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YcY2 ->YeLB Q ->
Q last /\reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R & W);split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YdSY entry last ret(fun s=>YuE s tx fence /\P s) (fun s=>Q s /\P s)M
(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C & R);split;[change(YuE(Yl t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0 & Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C & R & W)Ev;destruct(Read en z v At Arg R C Ev)as(C0 & Final & Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At(C & R & W)Frame Names.
split;[exact(YcMU pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YgJ pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C & R & W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend & Final & Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End QbrZ.

Module Qa0i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QTq QcU QaR Qh5 Qic QaA Qaq QaT QaO Qar Qcq Qbm Qav QdV QaB QaI Qat QafO QT QN QG QQ Qab Qac Qaf QU Qas QbC QY QZ Qad.
Import QBS QaFI QMJ QjK QajW Qcv2 QbL QsS QJ Qag.
Import extra.
Import QbrZ QaNp Qaa QJ Qdp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Definition Yar2 {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,Ya s(strlit "target")key /\Yj s msg 32=Word key) /\
YafA s bs tx msg fence first owns /\YuE s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition YcM4:=forall en fin v key(extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached QcQ.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Ya en(strlit "addr")key ->Yb5 20 wide key ->reg en wide ->YuE en tx fence ->
YcY2 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
Ygsi en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yh guestFn_modify_state_commit).


Definition YaNg(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached QcQ.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Ya en(strlit "addr")key ->Yb5 20 wide key ->reg en wide ->YuE en tx fence ->
YcY2 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
YeLB en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem Yb3v(s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
let call:=YsS(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcQ.creation_body entry call s ->lower<=clock t ->
Yar2 s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YaNg Q ->evaluate(call,s)=(None,t) ->
Q t /\reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(Y35 s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(YfV s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcQ.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read & Commit).
destruct(YkDS en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend & Final & Keep).
pose proof(YfV fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(Yd4 _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem Ygnv(s t:state 64 F):
let call:=YsS(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcQ.creation_body entry call s ->lower<=clock t ->
Yar2 s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YcM4 ->evaluate(call,s)=(None,t) ->
reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(Yb3v s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End Qa0i.

Module QaH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE Qbr QOE Qaqx QbXR Qan3 Qa0i QajW QY QU QrE Qa9S QcU Qic QaR QbK Qau Qai QA5 QQ QG QcQ Qad QJ Qbv Qag Qac Qab Qaa QaW Qaf Qao Qc5 Qb4r Qbo QaV QT QN Qap Qae.
Open Scope N_scope.

Import QaoO.
Local Example finish_body:Ym9(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaM Qdy QaQ.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YdpK:=forall s ls rt child z,
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
reached creation_body entry YeY s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ycl,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition YdpP:=forall q args s child ls rt r z,
reached creation_body entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition Yely:=YdpK /\YdpP.
Definition YcjX(call:state 64 F)ptr:=
exists finish install last val,
reached creation_body entry(Yh guestFn_create_finish)finish /\
reached(Yh guestFn_create_finish)finish YCF install /\
evaluate(YCF,install)=(Some(panSem.Return val),last) /\
reached YCF install(Yh guestFn_set_code)call /\
Yo install ptr /\Yck2 install call ptr /\Ya install(strlit "msg")msg /\
w2n msg+176<=w2n ptr /\forall a,watch a ->memory install a=memory entry a.
Definition YcjU:=Yely /\
(forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->
YcjX site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin /\forall a,watch a ->memory fin a=memory site a).

Theorem Yj99 last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
Yhq entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaQ.Ycl s ->
evaluate(QaQ.Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YG fr) ->
Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
Yar2 t bs tx msg fence first owns /\reg t /\forall a,watch a ->memory t a=memory s a) ->
YcM4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YcjU ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process & Restore) & Install)Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R & W);split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy).
{ intros s((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R & W);split;[exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(YgDm entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yar2 s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R & W);split;[exact(YkDx s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R & W)Enter E Flow.
pose proof(YbQ creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(YfV s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt & Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YCH _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(YbQ creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(Ye1O P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(YgQJ site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaN _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia)Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj _(proj2 ExecInit))))))))).
- unfold Ya;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YcKU P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs & Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key & Rt & Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs & Old)Eval;pose proof(YaN _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Ygnv entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt & Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R & W)Ev.
pose proof(YbQ creation_body entry YeY s(strlit "process_message") [Var Local(strlit "msg")]Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(YfV s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt & Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QaH5.

Module Qa3h.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
YTd body ->YeM Yk6(phrase_tree_check YRs Y5j 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->
registered en ->YuE en tx fence ->
YuE mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
refine(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>YuE s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
refine(YbWZ s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(YekX body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
refine(YbWZ x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+ apply(YjH x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v Code);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yh guestFn_account_deployable in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
YenM en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->
registered en ->YuE en tx fence ->
YuE mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End Qa3h.

Module Q8O.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example nonce_getter_checked:YeM Yk6(phrase_tree_check YRs Y5j 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->YuE en tx fence ->
YuE mid tx fence /\reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Y5g getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Q8O.

Module QavA.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qd1 QMe QY4.
Local Example pre_getter_checked:YeM Yk6(phrase_tree_check YRs Y5j 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y5g body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.

Theorem YkQU body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val
ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem Ye1M input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof. apply(YkQU getter(or_introl eq_refl)). Qed.
End QavA.

Module Qb4s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOE QcU Qic QaR QQ QG Qad QJ Qac QU Qbo QaV QT QN Qae.
Open Scope N_scope.


Import QaA6 Qalu QbC QbM.
Import alignment.
Theorem YdR5 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yy ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t(Yag owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark & old & fresh & warm & Ptr & A & Max & _).
unfold Yo in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as <-.
 
set(u:=set_memory(fun a=>if w2n a <? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yc46 false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a <? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y8S u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia)
(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+ intros b len[B|[-> ->]];[now left|right;lia].
+ intros a End;change(memory t a=(if w2n a <? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yc46 false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia)L F0 Ix Names Dom Byte Mem)).
Qed.
End Qb4s.

Module QbdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE Qbr QOE Qaqx QbXR Qan3 Qa0i QajW QY QU QrE Qa9S QcU Qic QaR QbK Qau Qai QA5 QQ QG QcQ Qad QJ Qbv Qag Qac Qab Qaa QaW Qaf Qao Qc5 Qb4r Qbo QaV QT QN Qap Qae.
Open Scope N_scope.

Import Qiu QaH5 Qb4s Q58 QIP Q2p Qan Qh5 QbC.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Ydpz:=Yely entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch /\
forall call site fin hp ptr len value,
reached creation_body entry(Yh guestFn_set_code)call ->
YcjX entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiA site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
let top:=Yaa hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiA,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yag owns hp top) ->reg fin(Yag owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem YgQU start:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
(forall a,watch a ->w2n YF<=w2n a /\w2n a+8<=w2n packet) ->
Ydpz ->YcjU entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other & Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YdMb call fin hp len _ _ _ value Mc Ptr Max Len(Yabk start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=Yaa hp(n2w 32))in *.
assert(Group:reg site(Yag owns hp top)).
{ refine(YdR5 call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YF)Mc Init Prefix Ptr H(Ymq _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group)as((Gr & Cat) & Keep).
split.
- refine(YfV last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yd4 last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End QbdD.

Module QdEO.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,Yo s hp /\YNS s tx hp.

Import QcsK QdI.
End QdEO.

Module QVN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcXq Qei Qbe Qag QaI Qaa QT Qaf Qab QQ QN QJ Qac.
Local Abbreviation destroy := (Yh guestFn_destroy_storage).
Local Abbreviation mark := (Yh guestFn_htab_set).
Local Abbreviation make_key := (Yh guestFn_sk_make).
Local Abbreviation del := (Yh guestFn_jdel).

Local Opaque evaluate Yi guestAst arithmetic_reader Yh.
Theorem YbKI {F}(en t:state 64 F)(P:state 64 F->Prop)ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,Yl z=Yl s ->P s ->P z) ->
(forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/ b=make_key \/ b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control & Mark & Make & Delete).
assert(Calls:YwI destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
pose proof(Lift(Yl u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
exact(Same u v(path_mapped _ _ _ _ M Visit)
(@YbP F 10 f Pure vs body ls sh Lookup u v _(YN _ _(proj1 M)_ _ Visit)Eval)D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step mark u v value(or_introl eq_refl)Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step make_key u v value(or_intror(or_introl eq_refl))Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step del u v value(or_intror(or_intror eq_refl))Visit Eval Iu). }
apply(Lift(Yl t)t eq_refl).
exact(YKw destroy en P(proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.
End QVN.

Module QckY.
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
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import Qas QME Qv9 QaR Qbls QcFr QcFs QzM Qjo QkQ QnD QjO Qem Qsw QjS QbM.
Local Opaque Yi evaluate.
Import QhX QlH.
Theorem YdQ3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YZ s bs tx msg fence first owns ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s tx spec r ->Ybb s hp r ->YCd s r) ->
YZ t bs tx msg fence first owns /\YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(YbxN s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & Gap).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(YuV s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(YuV s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybg s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yv r))by(congruence).
destruct(Yens s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(Yafo _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yadt s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(Ya07 s t ret(proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcS t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yb9T s t hp reg(old++pre)r post Group Unique Dom Byte(Yu7 s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact GroupT|split].
* exact(YeKB s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
* exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End QckY.

Module QdEP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.

Import QcsK QdI.
Import Q83 QaCk QaLh.
Import QckY QnD QaGw QmF Qbf QcU Qbo Qh5.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YkDR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->Yadu s dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg M Base(J & Cap) (Before & Bo & Arr & Tx & Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yd4 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Ybko del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:YwP s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YH)by(apply Cover;left;left;unfold Ybp;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(YeFF s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(YdQ3 en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)
Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G & C & Words).
+ intros _ h0 row H0((_ & Sel) & _)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+ split;[exact(YfV last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End QdEP.

Module Q0G.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QcU.
Theorem Yb8x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf /\len=64 \/p=YE bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[-> _]]];lia).
assert(WordFrame:forall b n a,YS b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YS;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:Ycr parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:YcF t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YA7 s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t hp r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yc1 s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q0G.

Module QVH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaqP Qblz Qch QT QU QQ QN QJ Qaa Qaf QbC Qaq Qab QTq Qf8 Qaz QaA QaR QcU QhX Qas QaO QaT QY QaI QZ QbT Qa4 QaL Qht Qae.
Open Scope N_scope.
Local Abbreviation destroy := (Yh guestFn_destroy_storage).
Local Abbreviation mark := (Yh guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F)key:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.QaqP.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(Ygb ProofBatch0074.QaqP.YbPM(fun _=>false)ProofBatch0074.QaqP.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YbcF en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem Ycyv {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=YE bs in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qf8.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(YZb en s tx(proj1 M)At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(Yc49 false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YA;rewrite(Ynn key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QVH.

Module QcKV.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QaVg QaCk QIr QdI QaW.
Open Scope N_scope.

Import QVN QdEP Q0G QVH Qf8 Qht QP5 Qdl Qbc.
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YkDg {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
Ybt en log ->YbH bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->Yj u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yadu u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J & Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qf8.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len /\YA b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YA;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YH))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s /\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(YbKI en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R & W);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R & W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R & W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(Ycyv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjn u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* exact(Yb8x u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
* intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+ destruct(YVF en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:Yj u tx 32=Word tab)by(unfold Yj;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YkDR u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcKV.

Module Qc5S.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QaVg QaCk QIr QdI QaW.
Open Scope N_scope.

Import QckY QaLh Qh5 QcES Qb8M QdF Qfo Qiu.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Example undo_control:checked_frame_control YeCO YdSs undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi guestAst Yh.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YkLE(body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\
Yj u tx(record_offset spec)=Word tab /\Ya u(strlit "t")tab /\Yadu u tab /\
(body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key /\Ya u(strlit "value")value /\
(forall b len,owns b len ->wide b len) /\YZ u bs tx msg fence first wide /\Yb5(record_key_size spec)wide key).
Definition Ye0T:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
YkLE body u \/ (reg v /\forall a,watch a ->memory v a=memory u a).
Theorem YkEx t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ye0T ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(R & W);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:YwI undo en P YdSs).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YdSs in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yh guestFn_htab_set);auto.
- lookup_merge_table_body L(Yh guestFn_htab_del);auto. }
destruct(Lift(Yl u)u eq_refl Iu)as(R & W).
apply(Lift v(Yl v)eq_refl).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv & Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec & tab & S & Mut & Slot & Tab & Links & Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key & value & wide & K & V & Inc & Group & Fit & Words).
destruct(YeZa false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)
as(_ & (Gw & C) & Cells).
split;[exact(conj(Yd4 v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(YdQ3 u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G & C & Cells).
+ intros _ h row H((_ & Field) & _)Ready;exact(Links _ row H ltac:(congruence)Ready).
+ split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,YeCO p=true ->YEH undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yl u)u eq_refl Iu)as(R & W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as <- <-;try exact Iu.
apply(Lift _(Yl _)eq_refl);split;[|exact W].
eapply YgJ with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yl t)t eq_refl).
exact(YKw undo en P(proj1 M)YeCO YdSs Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End Qc5S.

Module QaKj.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE Qbr QOE Qaqx QbXR Qan3 Qa0i QajW QY QU QrE Qa9S QcU Qic QaR QbK Qau Qai QA5 QQ QG QcQ Qad QJ Qbv Qag Qac Qab Qaa QaW Qaf Qao Qc5 Qb4r Qbo QaV QT QN Qap Qae.
Open Scope N_scope.

Import Qiu QaH5 Qb4s Q58 QIP Q2p Qan Qh5 QbC.
Import alignment.
Import QWd QaO QbdD QdEO QaPd QaT QaCk QaVg QTq Qas QdI QaD Qdp QbT QaA Qaq Qab.
Import QcKV Qaz Qb4 Qc5S Qak6 Qd7 QG7 Qam.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y2W:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition YdpO:=forall q args s ls rt rv z,
reached creation_body entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
Ye0T call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem YfKS:mapped entry ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n /\YA b n a) ->
YdpO ->
forall q args s body ls rt r z,reached creation_body entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call owns ->reg z owns /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcG s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z rv Eq Ev)as ->.
exact(conj(YfV call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(YkEx call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.

Definition YelA(process:Prop):=
(process /\YdpO) /\
forall call site hash ptr len,
reached creation_body entry(Yh guestFn_set_code)call ->
YcjX entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiA site ->
Yo call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
let top:=Yaa hash(n2w 32)in let wide:=Yag owns hash top in
w2n hash+32<=w2n top ->Yo site top ->
(forall x fin v tab desc,reached YiA site(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->reg x wide ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->Yadu x tab) /\
(forall x fin v key,reached YiA site(Yh guestFn_modify_state_commit)x ->
Ya x(strlit "addr")key ->Yb5 20 wide key ->
reg x wide ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_jset)u ->
Yj u tx 16=Word tab ->reg u wide ->evaluate(Yh guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->Yadu u tab) /\
(forall u z value,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_destroy_storage)u ->
reg u wide ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(Yh guestFn_destroy_storage)u(Yh guestFn_jdel)d ->
Yj d tx 32=Word tab ->reg d wide ->evaluate(Yh guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Yadu d tab)).

Definition YihV:=YelA
(YdpK entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem YgQL:mapped entry ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
Ybt entry log ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n /\YA b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
(forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(Yh guestFn_get_account)x ->Ya x(strlit "addr")key ->
Yb5 20 extra key ->reg x extra ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra /\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(Yh guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key /\Yb5 20 owns key) ->
YihV ->Ydpz entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key & AtEntry & OwnedKey) ((Process & Replay) & Writers);split.
{ split;[exact Process|].
exact(YfKS M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yag owns hash top).
set(P:=fun x:state 64 F=>reg x wide /\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong & Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address. }
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yb6p site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys(R & W);split.
+ refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R & Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yadu x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y8E hash top hash 32 Al(Ymq _ _) (N.le_refl _)Fit a W). }
pose proof(YlK creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(YgQY x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y2W tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y2W;cbn[List.In];tauto)
ltac:(unfold Y2W;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt & Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b & n & O & Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R & Prev)Run;pose proof(YaN _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide /\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln & Clear).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YlK creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(YkDQ x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+ intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW).
+ intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(YlK creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(YkDg u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Writers.
End QaKj.

Module Qbbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa0i QcU QaR QY QrE QQ QG QcQ Qdy QaM QJ Qag Qac Qab Qaa Qaf Qbo QU Qad QajW QN QT Qae QaFI Qiu Qarq.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YfKY(s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,Yl y=Yl x ->Q x ->Q y) ->
(forall(u z:state 64 F),mapped u ->Yx u=Yx entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya u(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->Yar2 z bs tx msg fence first owns /\reg z) ->
YaNg entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(Yamr entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qiu.Yyr creation_body entry _ YeY s _ _ z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(YgJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key & Reg).
destruct(Qiu.Yyr creation_body entry _ YeY s _ YeY marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qarq.YTA _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(Yb3v entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma YfZN(Q:state 64 F->Prop):
YaNg entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
YcM4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End Qbbb.

Module Qa9T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrE QBS QbCU QRV QTq QcU QaR Qh5 Qic QaA Qaq QaT QaO Qar Qcq Qbm Qav QdV QaB QaI Qat QafO QT QN QG QQ Qab Qac Qaf QU Qas QbC QY QZ Qad.
Import QaFI QMJ QjK QajW Qcv2 QbL QsS QJ Qag.
Import extra.
Open Scope N_scope.
Theorem YaIq {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybr u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
YafA en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(YuE en tx fence ->YuE t tx fence) /\
(exists key,Ya t(strlit "target")key /\Yj t msg 32=Word key) /\YafA t bs tx msg fence first owns /\reg t /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YaNf en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y35 s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(YfV s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:YZ call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(YEO s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Ya3J call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yd4 call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(YfJb call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account & Final & Keep).
set(out:=set_locals(locals s)fin).
pose proof(YfV fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
pose proof Group as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Mf & _).
assert(FinalCell:Yj out msg 32=Word key).
{ unfold Yj;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(YuE fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(YuE s tx fence);destruct Old as(Storage & Row);split.
- apply(YDb en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YVK en s tx fence Row Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(Yd4 out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End Qa9T.

Module QdEQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import Q4M Qblq QcFk Qyd Qcsp Qdi Qdu QaC QcFl.
Import Qadz QchY QbfY Qni QfF.
Theorem YkDw {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->YzB s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+YclS /\Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory x a=memory s a).
change(k<=99+YclS /\P t).
apply(Yb3w s t rv k P M Ready Run Work).
- intros x y E(Rx & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx & W).
destruct(YdTx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry & Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YD en ev)by(change(YD(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybd en)by(change(Ybd(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YsT en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
destruct(YdQ1 en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz & Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QdEQ.

Module Qbj0.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qd1 QMe.
Import QdH QavA QafO QY4 Qax Qjb QaV Qaq QaI QZc QxQ QaO Qar Qbm Qa9 QaG QaT Qbb Qbn QfT QcT QtS Qc5 QV8 Qain QabH Qdd QabN Qmc QbF.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with
|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaE root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member pre_getter=true /\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ydgk {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
YTd root ->mapped en ->reached root en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
YZ call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->Yaf r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & Bs & Ts & Bl & Tx & W & Group & _)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbQ root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YaJJ root en call Source(proj1 M)Inside)as(field & holder & dst & key & Choice & Fields).
refine(YgXu call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & _).
- rewrite Ts in G;injection G as <-.
destruct(Ybg call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre & it & post & Eq & (_ & Field) & _).
change(Yj call tx 8=Word(Yv it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as <-.
destruct(Ybg call bs _ old YaC Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre & it & post & Eq & (_ & Field) & _).
change(Yj call bs 72=Word(Yv it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:YeM Yk6(phrase_tree_check YRs Y5j 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start YaX depth ->
reached YaX depth pre_getter en ->YdS cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yc3Y en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site & v & Empty)]Prior;unfold Q in *;[now rewrite Mem|].
rewrite(Ycpw input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(Ydgk en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in *.
+ pose proof(Yn _ _ _ _ _ _ Read Site)as Rw;destruct(Y5k depth x cap(YN _ _(proj1 M)_ _ Depth)Order Rw)as(fp & sp & Fp & Sp & Lim).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & _).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(YadZ input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;pose proof(proj1 Init)as(top & _ & _ & _ & _ & _ & HMax & Bst & Txf & Fenc & Msf & E & _);lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End Qbj0.

Module QbYX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qain QlF Qiq Qdd QjC QiB Qj5 QQP QJ QN QT Qax Qcp Qdc Qcu Qah Qjb.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YB3 neutral getter=true /\check_live false getter=true /\YpF getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yewo {F}(en st:state 64 F)cap:
code en=Yi ->YdS cap(globals en) ->reached getter en after_block_read st ->YdS cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(YdlV getter en st cap after_block_read YRs witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem Yf3z {F}(en st:state 64 F)cap rv:
code en=Yi ->YdS cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->YdS cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(YXc getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition YiV6:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))YiV6.
Definition Yf3t:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)Yf3t=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf3u {F}(en st:state 64 F)r key:
code en=Yi ->List.In key Yf3t ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed & Base).
exact(Yao key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QbYX.

Module Qbr0.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qd1 QMe.
Import QdH QavA QafO QY4 Qax Qjb QaV Qaq QaI QZc QxQ QaO Qar Qbm Qa9 QaG QaT Qbb Qbn QfT QcT QtS Qc5 QV8 Qain QabH Qdd QabN Qmc QbF.
Import Parameters.
Import Qbj0 QC6 QdW.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with
|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaE root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member getter=true /\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcrO.
Theorem YgWI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->YdS(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yc3Y en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site & v & Empty)]Prior;unfold Q in *;[now rewrite Mem|].
rewrite(Ycpw input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(Ydgk en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(YadZ input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)
High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.

Theorem YfLm input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->
reached prologue parent getter en ->YdS(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(YgWI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin(Yn _ _ _ _ _ _ Depth Read)
(fun x At=>YgHp parent x(w2n a)(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)
Order(Yn _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End Qbr0.

Module Q0r.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qd1 QMe.
Import QdH QavA QafO QY4 Qax Qjb QaV Qaq QaI QZc QxQ QaO Qar Qbm Qa9 QaG QaT Qbb Qbn QfT QcT QtS Qc5 QV8 Qain QabH Qdd QabN Qmc QbF.
Import Parameters.
Import Qbj0 QC6 QdW.
Import QbYX Qbr0 QMG QlO Qcf QdX QaE Qac Qap.
Theorem YkDB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
YG ev ->w2n rec+104<=w2n ev ->Ya0 en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ya0 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:YdS(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>Yf3u en mid _ key Ce I Run).
split;[unfold YD in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YaC0 en mid ev Stack).
+ intros a Field;pose proof(proj2(Yaoa ev rec a Fr Gap Field))as Above.
assert(Order:YdS(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YgWI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yewo en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+ destruct(Yf3z en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q0r.

Module QdER.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qd1 QMe.
Import QdH QavA QafO QY4 Qax Qjb QaV Qaq QaI QZc QxQ QaO Qar Qbm Qa9 QaG QaT Qbb Qbn QfT QcT QtS Qc5 QV8 Qain QabH Qdd QabN Qmc QbF.
Import Parameters.
Import Qbj0 QC6 QdW.
Import QbYX Qbr0 QMG QlO Qcf QdX QaE Qac Qap.
Import Q0r RegisteredStackPhrase.
Theorem Yjc2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->YG ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
let observed:=YbNV origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R & St & W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Site))))))). }
pose proof(Yn _ _ _ _ _ _ Root Site)as At.
destruct(Ye1M input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1 & W1).
pose proof(YkDB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QdER.

Module QawS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QM3 QQ8 QyW QbK QU QJ QQ Qay Qa1 QaQ QZ Qap Qcf Qaa Qbv QaN QcL QY QfD QW8 QaK.
Import QaE Qac QN QT Qab Qaj QcR Qam.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YbIp input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->YD s child ->
Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yasz start s(proj1 M)Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(YeD input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
pose proof(YeD input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(Yf0t op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)
as(fp & sp & fr & rec & base & _ & _ & _ & Named & _ & _ & _ & _ & _ & _ & Height & _).
unfold YD in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as <-;change(Yj(Yl s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QawS.

Module RegisteredDispatchFrame.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YbNV origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YkDs s t op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->observe z) ->
evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz) & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(YdQ1 z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1 & W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module QdES.
Import panLang.
Import QU QN.
Import QT QiU Qam QaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import RegisteredDispatchFrame QaV8 QHr Qank QbWO Qbp QJ Qaf.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YbNV origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YkCK s t current target:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s Yan=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached Yz s(Yh guestFn_get_account)x ->
Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(Yis Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in *.
eapply YkDs;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YbnL as(cost & Route).
pose proof(YdVY Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(YeL0 en fin(n2w 71)YbkL(Yh guestFn_op_selfbalance)r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YbkL(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YbPA _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_ & St & _);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply YkEu;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QdES.

Module QdET.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Theorem YkCL {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached QG.entry_call initial Yz a ->
Yedl initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x /\w2n x+8<=w2n packet) ->
eval a Yan=Some(ValWord(n2w 74)) ->Yce a ->
evaluate(Yz,a)=(None,b) ->
Ybr a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybr b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall x,watch x ->memory b x=memory a x) /\Yce b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev & rec & Fr & Small & Gap & Stack)Call Reg.
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(YhKY initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- refine(Yc45 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)
(path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L & Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QdET.

Module QdEU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qh8 Qb2P QTx Q8U Q4M QQ QY Qac Qap QOC.

Open Scope N_scope.

Theorem YkDy {F}(s t:state 64 F)exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YerC s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(Ywz,s)=(None,t) ->
Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev & rec & Empty & Ev & Cur & Fr & Low & Gap)Err Call.
destruct(YiKL s t exn(proj1 M)Err Call)as(err & ls & u & rv & _ & Arg & Body & End).
destruct(YcPL(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys & Words).
refine(Ya9f Ywz s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
End QdEU.

Module QcKW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Local Definition YdJu f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match Yy4 f with finish_other=>YdJu f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhAo f:finish_allow f=true ->Yy4 f=finish_other ->YdJu f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match Yy4 f with finish_other=>YdJu f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition Ye0S(root:prog 64)(start:state 64 F)lower :=
forall q args s body ls rt r z,reached root start q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.

Definition YgjX(x call:state 64 F)parent:=
exists child hp,Ya call(strlit "child")child /\w2n child+280<=w2n parent /\Yo call hp /\
YgjW x call bs tx msg dir hp parent owns watch.
Definition YeNA(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata")then
reg call ->exists ev,YD x ev /\YG ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yb8D bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore")then True
else if bool_decide(f=strlit "create_finish")then reg call ->
(exists child,YD call child /\YG child) /\
(forall ret,r=Some(panSem.Return ret) ->YehF call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child /\YHl(memory call)child 168 264 /\YHl(memory call)child 176 272) ->
reg call ->YflA call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->
exists parent,YD call parent /\YG parent /\
(~Yajv call parent ->~YgjX x call parent ->YeiN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition YehH(en:state 64 F)lower :=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Yy4 f<>finish_free ->
match Yy4 f with finish_other=>YeNA x call z f args lower r |_=>reg call ->YM2 x f args end) /\
(forall de dv x r z,YaoS(panLang.Store de dv)=true ->reached Qcz.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->YaU r ->lower<=clock z ->reg x ->
exists ev,YD x ev /\YG ev).

Theorem YkCR(initial en z:state 64 F)r lower:
mapped initial ->reached QG.entry_call initial Qcz.finish_body en ->mapped en ->Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ye0S Qcz.finish_body en lower ->YehH en lower ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore(Calls & Stores)Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x /\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgJ y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx & W);destruct(S Rx)as(Ry & Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcz.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:YdX Qcz.finish_body en P Qcz.finish_body).
{ refine(YiKM Qcz.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Ya9f _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Ya9f _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev & Ev & Fr).
destruct(Yqg _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[YaoS]in H;destruct(Yi5 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YT4 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YalI _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR x de k ev dst Off Ev Dst);cbn;split;[apply(Ypy ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YP _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YM2 x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yy4 f)eqn:Kind.
- left;unfold YM2;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold YeNA in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+ apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child & Active & Placed) & Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(YgQH(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(YhAo f Pick Kind)as Name;unfold YdJu in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent & Active & Placed & Writes).
destruct(classic(Yajv(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcG x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Ya9f _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(YbYl(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(Yn _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(YgjX x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+ destruct Live as(child & hp & Name & Gap & Ptr & Geometry).
destruct(YcG x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
pose proof(YktK initial x site args body ls rt M0(Yn _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YkDJ x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post & Words & Capacity);exact(conj Post Words).
+ exact(YkEK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(Yh6a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcG x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
* destruct Matched as(child & Ch & Ac & St).
exact(Ya9f _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(Ycsn(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
* intros AtCall;exact(YkCF(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(YdQ2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed(Yqg _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbSl.Yb9f x _ body ls rt(proj1 Mx)Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(YdQ0 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Ya9f body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(Yb2g x y f args body ls rt o Mx(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcKW.

Module Qc5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb2P Q8U Q4M Qic QaR QcU Qaa QaK Qa1 Qbp Qay QaH Qh9 QeO QJ Qac Qag QaV Qap QQ QG QU.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YeYX(s:state 64 F)(byte:word 8)lower:=
let entry:=YaY s(w2w byte)in
forall steps leaf,YfR(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->Yaf res ->lower<=clock z ->reg entry ->
reg z /\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->YerC z).

Theorem Yk5y(s t:state 64 F)(byte:word 8)lower:
eval s Yan=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YeYX s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=YaY s(w2w byte))in *.
assert(In:List.In(N.to_nat(w2n byte))YyO)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold Ye3b in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(YfR(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YkK _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_ & Route & _).
assert(Re:reg en)by exact(YfV s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(w2w byte)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End & Words & _).
split;[exact(YfV z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz & Words & Layout).
destruct(Layout exn eq_refl)as(ev & rec & Empty & Ev & Cur & Fr & Low & Gap).
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(e:=set_locals ls(dec_clock caught))in *.
pose proof(YcPL e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(YfV z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(Ya9f _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru & Older).
split;[exact(YfV u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End Qc5T.

Module Qc5U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QiR Qep Qoq Qoc QaY Qa1 QU QaQ Qca QQ QqQ QT QN Qek QLA Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
exists ep,evaluate(Qep.epilogue_call,s)=(None,ep) /\
(evaluate(YoH,ep)=(None,t) \/ (eval ep Yky=Some(ValWord(n2w 0)) /\evaluate(YfB,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If Yy9 YG5 panLang.Skip,s)=(None,t))in Run.
assert(On:eval s Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya3 _ _ _ _ Run)as(x & Skip & Tail);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Tail)as(ep & Epi & Choose);exists ep;split;[exact Epi|].
unfold YXe in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep Yky)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End Qc5U.

Module Qlv.
Import RegisteredStackPhrase QdES Qdp Qcf.
Import QdET Qash.
Import Qqr Qbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import Q4M Q8U QdEU QcKW Qb2P Qc5T QcO QbfY Quf Qblq.
Import QaPc QZe QbK.
Lemma YdsN {F}(s:state 64 F):
Ya s(strlit "done")(n2w 1) ->reached Ybv s Qep.epilogue_call s.
Proof.
intros Done.
assert(On:eval s Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybv s YG5 s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If Yy9 YG5 panLang.Skip)s YG5 s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import Qc5U.
Lemma done_finish_branches {F}(s t:state 64 F):
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
exists ep,evaluate(Qep.epilogue_call,s)=(None,ep) /\
(evaluate(YoH,ep)=(None,t) \/ (eval ep Yky=Some(ValWord(n2w 0)) /\evaluate(YfB,ep)=(None,t))).
Proof. apply Qc5U.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfRY(s:state 64 F)lower :=
(forall en res z,reached Ybv s Qcz.finish_body en ->Yaf res ->
evaluate(Qcz.finish_body,en)=(res,z) ->lower<=clock z ->
YehH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached Ybv s Ywz h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(Ywz,h)=(None,last) ->lower<=clock last ->reg h ->Yetx h).

Definition YmD(a:state 64 F):=forall ev,YD a ev ->
exists current target,w2n current+40<=scratchStart /\Yj a ev 112=Word current /\
Yj a current 32=Word target /\Yb5 20 owns target.
Definition Yiyd(s:state 64 F)lower:=forall en mid val key ev rec origin,
reached driver s(Yh guestFn_get_account)en ->YG ev ->w2n rec+104<=w2n ev ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
let observed:=YbNV origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition YeYT(s:state 64 F)lower :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->reg a ->Yce a ->YfRY a lower /\
(Ya b(strlit "go")(n2w 0) \/Yce b)) /\
(forall a b(op:word 8),reached driver s Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->lower<=clock b ->
~Yer a op ->w2n op<>74 ->(w2n op=71 ->~YmD a) ->Yx a<>Yx s ->(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\
(Ybh a ev 16=0 ->w2n op=71)) ->reg a ->Yce a ->
YeYX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower /\Yce b).

Theorem YkDt(initial s t:state 64 F)rv lower:
mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yedl initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->Yiyd s lower ->YmD s ->(forall ev,YD s ev ->Ybh s ev 16=0) ->Yce s ->Ye0S bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->YeYT s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish & Dispatch)Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(Yj9S s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp & os & fs & warm & H & Al & Max & _) & _) & _);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(YkCQ x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga & Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y /\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(YfUw a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+ intros x y Same(Rx & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+ intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc & W).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(YdsN a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz & Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep & Epi & [Exit|(Kind & Arm)]).
{ split;[|left;exact(Yatr ep b Exit)].
apply(Pass ep b(YdTx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b(YP _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child & Handler) & Next).
assert(EmptyA:Ybd a)by(destruct Sa as(ev & rec & Fr & Low & Gap & Ev & Cur & Empty & _);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(YkDz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(YkCR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (Yqg _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(YkDy h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here)Owned Room Before(YiKV h(Yqg _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga & Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(YkCL initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0(Yn _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E(proj1 Ga))as(Rb & W & Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71 /\YmD a))as[(Byte & Identified)|Missing].
{ destruct Sa as(ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YkCK a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(Yn _ _ _ _ _ _ At Here)Fr Gap Body
ltac:(pose proof(YaN _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb & Sb & W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(YbAE a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yx a<>Yx s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YD a ev ->YD s ev)by(unfold YD;now rewrite Gl).
destruct Sa as(ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybh,Yj;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold Yj in *;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf & Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(Yk5y bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qlv.

Module QcbT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo QsS Q4L QaR QhX Qv9 QbM QQ QN QT QhH QEJ QP4 QeG Qap QZ QbF Qaq.
Open Scope N_scope.

Import QcU Qag.
Import Qa22 Qac QaW Qbv Qao Qc5 QJ Qaf Qaa QeV Qd7 Qam Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YaOg:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\Yeu(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YeZc {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v /\Q v /\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\Q t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x /\Q x /\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y /\P y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy).
{ intros x(y & My & ((Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru & Qu & Words)Frame High Names Ix;split;[exact(YgJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0 & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg & Q0 & W).
pose proof(YaN _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia)Reg Q0)as(End & Qend & Move).
apply(Intro v(YP _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(YaZr en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y _ args body ls rt r C(proj2 YaOg)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 YaOg)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcbT.

Module QbPv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdW Q3B Qag Qaf Qao QJ QN.

Import QB0 QlG.
Local Opaque evaluate Yi.
Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma Yhen {F}(s:state 64 F)msg off value:
Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybc _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem YczD {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->YJ q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yj p ev 112=Word msg ->
Yj p msg 16=Word from ->Yj p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=Yh guestFn_move_ether /\Ya(set_locals ls(dec_clock x))(strlit "sender")from /\
Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbMy p x q _ msg(proj1 M)At Here(YUX _ _ _ Ev Dom Link))as Named.
pose proof(Ybwn p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount & Decl).
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w & _ & S & _).
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' & _ & T & _).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(Y8B p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(Yhen x msg 16 w Named S))Src
ltac:(rewrite D;exact(Yhen x msg 32 w' Named T))Dst Enter)as(B & _ & H).
exact(conj B H).
Qed.
End QbPv.

Module Q7X.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Import QamX QW1 QRV Qar Qa4.
Local Opaque evaluate Yi guestAst.
Lemma YU4 {F}(s t:state 64 F)bs tx msg fence first owns h:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence /\YNS t tx h.
Proof.
intros R Low Ptr(Storage & bound & Hb & Acct)Dom Byte Ts Keep.
pose proof R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
- refine(YDb s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(YhVs s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.

Lemma Yaox {F}(s:state 64 F)tx h top:
YNS s tx h ->w2n h<=w2n top ->YNS s tx top.
Proof.
intros(r & Slot & L & Wd & Wide & Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(Yfr s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma YNQ {F}(s z:state 64 F)bs tx msg fence first owns h top:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YU4 s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0 & Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(Yaox z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
YTd body ->YeM Yk6(phrase_tree_check YRs Y5j 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
refine(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YNQ s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R(S & h & Ptr & A).
destruct(YcM7 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(YNH z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\YNS z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YNH z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YU4 x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+ apply(YjH x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v Code);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Q7X.

Module QbYY.
Import Qbn.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Import Q7X QIr QW1 QavA QcbT QWd QcKV Q1m QAy QaJe QdI QaD Qaz QY QaCk Qf8 QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Theorem Yga4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb5 20 owns sender ->Yb5 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
Ybt en log ->YbH bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
Ya u(strlit "addr")key ->Yb5 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\(commit_rows t tx fence /\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto).
refine(YeZc en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence /\forall a,high a ->memory s a=memory en a)lower ret
ltac:(intros s z h top _ R Frame Upper(C & W);split;[exact(YNQ s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows & Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key /\Yb5 20 owns key).
{ destruct(YSL en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(Yn _ _ _ _ _ _ Root At)Body Time Room
(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key /\Yb5 20 owns key).
{ destruct(YND en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & Bt & Tf & Fm & Mf & End & _).
change(w2n h<=scratchStart)in Max;lia. }
destruct(Yb8B u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At)Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QbYY.

Module Qbxj.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qiq Qgg QT Qax QaU Qch Ql9 Qbi QcS QQ QaQ Qf9 Qai QcL Qac Qag Qaf Qao QJ QcR Qcl QbG QN QG Qjv Qaw.

Open Scope N_scope.

Local Abbreviation YkG := (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=
match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := Yavg(strlit "frame_start")p.
Definition Yaqv(p:prog 64) :=
match p with
| Seq a(panLang.Return(Const w))=>Yavg(strlit "frame_start")a && bool_decide(w=n2w 0)
| _=>false end.
Local Definition startup_tail_mark p := Yae8 p || Yaqv p.

Local Example startup_origins_checked:
YAm startup_body_mark Yl2 startup_name /\
YAm startup_call_mark startup_tail_mark Yl2 /\
excludes_site(YhI startup_body_mark Yl2)(fun _=>true)QG.entry_call=true /\
excludes_site(YhI startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true /\
startup_body_mark QG.entry_call=false /\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup(p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(YeS invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark YkG=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
Yaqv p=true ->p=Qgg.YVf.
Proof.
unfold Yaqv;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply YaNA in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque Yi evaluate.

Theorem Yf0A {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start YkG entry ->
exists caller,Yl entry=Yl caller /\
(reached QG.entry_call start Ycq caller \/
reached QG.entry_call start Qgg.YVf caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(Ygb _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(Yc9 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply YaNA in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygb _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Ybzv in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call YDi)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qgg.YVf in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(YaE startup_body_mark YlE)(functions guestAst)=true /\
forallb(YaE startup_body_mark Yjl)(functions guestAst)=true /\
excludes_site startup_body_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yksv {F}(start entry:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YkG entry ->lower<=clock entry ->Y7 entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A & I & M).
exact(YkX startup_body_mark start entry YkG lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End Qbxj.

Module QckZ.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qcr Qnp Qdc Qaf Qao QJ Qaa QN Qa3 QG.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qcr.callees p).






Local Opaque Yi.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
End QckZ.

Module QbKF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbyI Qci Qks Qgg QT Qah Qdd Qau Qap Qbxj Qbu Qaj QaN Qnp Qd5 QaZ QQ Qmc QKj Qai QnX QckZ Qaf QfO Qao QJ Qac Qag Qpi Qaa QcR Qcl QN QG QkD Qam Qav QbU Qaw Qlu QpI QyU.

Open Scope N_scope.

Local Abbreviation child_body := (Yh guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges Yaqv child_body Qgg.YVf /\
spine_check child_start_edges Yaqv YZr child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition YfDa := before_mark YZr Ymh.
Local Definition YehK(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition YguT:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb(fun k=>List.forallb(entry_ok k YehK)(functions guestAst) &&
keeps_key k YehK YfDa)YguT=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Yh1j {F}(en caller:state 64 F):
code en=Yi ->Yaht caller Ymh en ->
forall key,List.In key YguT ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfW _ _ _ _ _ Path)as(finish & Run & Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table & Kept).
rewrite <-(f_equal snd Same:globals finish=globals caller).
exact(Yao key YehK Table(YfDa,en)Code Kept _ _ Run).
Qed.

Local Lemma YgLo {F}(start caller:state 64 F):
code start=Yi ->
reached QG.entry_call start Qgg.YVf caller ->
Yasg(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route & Stops).
destruct(Ye9 _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(YN _ _ Code _ _ Origin)as Ce.
pose proof(YxG _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(Yaht caller(Dec(strlit "csnap")One(Const(n2w 0))
(Seq YfX YaGe))en)in Path.
pose proof(Yab0 YZr Yaam caller en(strlit "csnap")One(Const(n2w 0))
(Seq YfX YaGe)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(YacM YZr Yaam caller _ YfX YaGe
eq_refl Enter)as(checked & Prefix & Rest).
destruct(YacM YZr Yaam caller checked YbVW _
eq_refl Rest)as(guarded & Guard & Tail).
pose proof(YbQe caller guarded _ Tail)as Before.
destruct(YacM YZr Yaam caller guarded Yb4P Ymh
eq_refl Before)as(setup & Open & After).
assert(Cguard:code guarded=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbI _ _ guarded setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cguard YavO Lookup)as ->.
pose proof(YamZ(set_locals ls(dec_clock guarded))out value Cguard Run)as(_ & rec & Current & Order).
set(z:=set_locals(locals guarded)out)in *.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(Yh1j z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp & sp & Fp & Sp & Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+ rewrite K;[exact Sp|right;right;left;reflexivity].
+ exact Le.
Qed.







Local Transparent Yi.
End QbKF.

Module QdEV.
Import QZf.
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

Import QbXA Qwe Qb9H QaNh Qbe QfI Qag Qln Qat Qac Qav QaB Qnr Qay QaH Qbrl QaE Qj7 Qa4d Qax Qlb Qct Qcu QbO QfC QaIk Qf1 QaS QbJG QbOb.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yiz0 {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x /\
QJ.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@YsA F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YKd _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YgWi _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(YaB log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply YoG in End;subst fin.
destruct(YaQ YI log_site x)as(cost & Work).
destruct(YBG _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import QZ QY QU Qad Qae Qce.
Local Example heap_checks:forallb(YaE Ya19 writer_family)(functions guestAst)=true /\
YjK[]emitter=true /\YhO emitter=true /\excludes_site YlV Yl9 emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Yme emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yjeb input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG parent ->YD en parent ->
Yo en hp ->w2n hp<=w2n Yy ->YgE en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YYH t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yiz0 en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- exact(YaZV en t parent _ Same(YdwW en parent cursor Lower Fresh)).
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(Ydtf input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))
as(l & data & Lo & Bounds & End & Field & Data & Count & Cap).
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct(YhCT(set_locals ls(dec_clock x))z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)
as(_ & Scratch).
apply(YaZV z t parent _ Same);exact(Yk4d z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QdEV.

Module QcKX.
Import Qah.
Import Qc5 Qak Qac Qam Qcl Qae Qap QaB.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Q8O QY4.
Import QavA QcbT QWd QcKV Q1m QAy QaJe QdI QaD Qaz QY QaCk Qf8 QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import Qbn Q3B Qbg QsS QbPv QbYY Q7X QW1 Qa4d Qj7 QkG Qbpr QbOc QB0 QeV QaF QaV Qic QSw Qap QdW QrV QaQ QZ QbF Qad Qbq Q4M Qd7 QaE Qaai.
Import QX0 QXv Qbr0 Qbxj QbKF Qdd Qko Qmc QkD.
Import Parameters.
Import QbXA QdEV.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl: FLOOKUP Yi(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:Yeu(strlit "move_ether")=true /\Yeu(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QMq QHF QZ4.

Theorem YfLa input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(exists dst,Yj s msg 32=Word dst /\Yb5 20 owns dst) ->
YD s child ->YG child ->Yj s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
YbH bs tx log bo arr floor ->
(forall en,reached startup s move en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\YgE s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->YMo s bs tx msg fence first ->
YcNc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst & Target & QD)Active Fr Link Away Geo Journal(rec & Cur & Low & Gap & FreshS)RowsStart(from & extra & FromS & FromQuery & GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YD p child)by(change(YD(Yl p)child);now rewrite Frame).
assert(LinkP:Yj p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Yca p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq Yug YjT)(YBV p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YUX p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p Yug(YBV p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:YZ p bs tx msg fence first extra)by exact(Yui s p bs tx msg fence first extra Frame GroupS).
pose proof(Yp6 p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Yb5 20 wide from).
{ destruct FromQuery as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yj p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->YdS(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yf0A start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:Yasg(globals s)).
{ change(Yasg(globals(Yl s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ybau start caller(proj1 M)R).
- exact(QbKF.YgLo start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YJ site(strlit "move_ether")args ->
reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->
Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yl p)tx fence);now rewrite Frame).
assert(Dst:Yj p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Target)).
destruct(YczD p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(YcG x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(YbiG p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(YgJ p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP))
(or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto).
pose proof(YNQ p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr & Cat);split;[exact(Yd4 st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence /\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz & (_ & Hi) & Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(Yga4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Room Range
(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+ intros a W;destruct(Covered a W)as(b & len & R & Fit);exists b,len;exact(conj(or_introl R)Fit).
+ destruct QD as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_introl R)Cell)].
+ intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(YfLm input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(Yn _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(Yn _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbQ _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(YfV x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold Ycke in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz & Above & W);split.
+ split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yq by(pose proof(w2n_lt child);lia);lia]].
+ intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YD in Ap,A;rewrite Ap in A;injection A as <-.
apply(YdwW z child(rec+n2w 103)%w Low).
apply(YtZ p z child(rec+n2w 103)%w Fr).
* change(YgE(Yl p)child(rec+n2w 103)%w);now rewrite Frame.
* intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(YbiG p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcG x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:YgE p child floorA)by(change(YgE(Yl p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YJ q(strlit "emit_transfer_log")actual ->
YgE u child floorA).
{ intros q u actual Path H;apply(YtZ p u child floorA Fr Fresh);intros w Later.
refine(YYA input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YjcM input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz & W).
split.
+ split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YbEY input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+ intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YD in Ap,A;rewrite Ap in A;injection A as <-.
destruct(proj1 Re)as(h & os & fs & warm & Ptr & _ & Max & _).
refine(Yjeb input ctxt s0 k en z child floorA h value D M
(Yn _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yam _ _(proj1 QlK.closed_active_frame)_ _ _ _(proj1 Mp)
(proj1 QlK.prologue_keeps_active)At))Ap).
Qed.
End QcKX.

Module QaTT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbf QaR Qes Qfn QaIn Qar Qaq Qbo Qad Qbx Qa9 QqU Qc4 Qd2 QdJ QiI QOr Qk2 Qab QZ QQ QG QU QaG Qbm QaI Qae Qa4 QmF QjO QbM QY QbW QaA Qcq Qbn QaT QcV Qbb QaO QbI QaL QlH QdU.
Open Scope N_scope.

Theorem Ybkp {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h & old & fresh & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold Yo in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YS b k msg 176 ->YA b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(Ycu s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YS;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaP t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaP s msg row item ->YaP t msg row item).
{ intros row item[<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:YcS t top owns((old++fresh)++ws0)).
{ apply(Yki s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QaTT.

Module QdEW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Import QaGv QaMQ Qov QAE QdH Qaq5 Qak6 QaJH ProtectedGlobal Qah QaTT QcU QhX Qai QG Qaa Qac Qbo.
Lemma Yh27 {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfl(strlit "ev")200)(Const(n2w 0)))(Seq Ybxm(Seq Ybsf YaoQ))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(Ybi _ _ _ _ First)as(Lu & Gu),(Ybi _ _ _ _ Second)as(Ly & Gy).
assert(Eu:YD u child)by(unfold YD;rewrite Gu;exact Ev).
assert(Ey:YD y child)by(unfold YD;rewrite Gy;exact Eu).
destruct(YbE _ _ _ _ _ _(Ybc s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_ & Written & Wu).
destruct(YbE _ _ _ _ _ _(Ydy u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_ & _ & Wy).
pose proof(YP _ _ _ _ First M)as Mu;pose proof(YP _ _ _ _ Second Mu)as My.
destruct(YdQJ y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(Yew9 z last child err a(YP _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YaGb YaoQ last a(proj1(YP _ _ _ _ Halt(YP _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YaoQ eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem YjDC {F}(start h t:state 64 F)lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(Ybhe start h t lower child msg rv Yxv registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u(proj1 Mh)Snap Call)as(Frame & Names).
pose proof(f_equal(@memory _ _)Frame:memory u=memory h)as Mem.
intros a Low;rewrite <-Mem;apply(Yh27 u t child msg bank err rv a(YP _ _ _ _ Call Mh)Fr).
- change(YD(Yl u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import QaR QaA QbM.
Theorem YkEn {F}(start h t:state 64 F)lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
Ybr h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(YjDC start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys & Words).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(YgJ h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M At)Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QdEW.

Module QbnQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Import Qbi QjZ QbD QEM Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m Qax QRT QaP Qbz QZ QaJ QY QkO QFs QaE.
Import Qaeq.
Import QaI Qac QFF Qjn.
Local Example create_arm_exits: never_normal Yacs=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YcQx {F} raised root(start en t:state 64 F)child msg ret:
reached root start YaF en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yaj en child 112 msg ->
Yj en msg 24=Word(n2w 0) ->
evaluate(YaF,en)=(Ydq raised ret,t) ->
exists s last,reached root start Yacs s /\Ya s(strlit "msg")msg /\
Yl s=Yl en /\Yl t=Yl last /\
evaluate(Yacs,s)=(Ydq raised ret,last).
Proof.
intros At Ev(Dom & Link)Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(Yara raised _ _ _ _ _ _ _ Run)as(v & last & Read & Tail & Exit).
rewrite(YeC en child 112 msg Ev Dom Link)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(R:reached root start YaNC s).
{ eapply reached_child;[exact At|apply dec_run;[exact(YeC en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s YKa=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal YX3(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(Yj en msg 24=Word v)in T;rewrite Zero in T;injection T as <-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s YKa)as[[[w]| |]|]eqn:G;try(destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run YKa Yacs panLang.Skip s(n2w 1)G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(Yacs,s))as[[res|]z]eqn:E.
+ now inversion Tail.
+ exact(False_rect _(YcYL _ create_arm_exits _ _ E)).
Qed.

Import Qm7 QbL.
Import extra.
Definition YYZ:=match Yacs with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:Yacs=DecCall(strlit "pre")One(strlit "get_pre_state_account")[Ybjt]YYZ.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yacs YYZ Yh.
Theorem Ycm3 {F} raised root(start s t:state 64 F)msg key ret:
reached root start Yacs s ->code s=Yi ->Ya s(strlit "msg")msg ->
Yj s msg 32=Word key ->evaluate(Yacs,s)=(Ydq raised ret,t) ->
exists en fin v post last,reached root start(Yh guestFn_get_pre_state_account)en /\
Ya en(strlit "addr")key /\Yl en=Yl s /\
evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start YYZ post /\Yl post=Yl fin /\
evaluate(YYZ,post)=(Ydq raised ret,last) /\Yl t=Yl last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(Ya4j raised _ _ _ _ _ _ _ _ _ _ C(Yhw(strlit "get_pre_state_account")eq_refl)At Run)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite C in Lookup;destruct(YdY _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w & -> & Addr & ->).
change(match eval s Ybjt with Some a=>Some[a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s Ybjt)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(YJb s _ 32 w E)as(m & L & Cell).
unfold Ya in M,L;rewrite M in L;injection L as <-;rewrite K in Cell;injection Cell as <-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End QbnQ.

Module Qbr1.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QZ Qap Qae Qbo Qad QJ QQ QG QN QT Qbw QAV Qqv QFo.
Import Qbh9 QajW QOE QMe Qbv Qag Qbe QaV QbjI Qab Qaa QbV Qbr QOU ProtectedGlobal QhJ Qa2 Qc5.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import QalS QU Qd1 Qao.
Import extra.
Local Opaque evaluate Yi.
Import QbnQ Qjn Qm7.
Import Qan3.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YG child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp /\aligned 3 hp /\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,YaCI child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x /\YD x child.

Definition YfJS:=match YYZ with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:YYZ=DecCall(strlit "e")One(strlit "acct_is_empty")[Var Local(strlit "pre")]YfJS.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:YeM(arithmetic_read_only(arithmetic_reader 5))Yps YfJS=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbpW raised(s t:state 64 F)ret:
mapped s ->live s ->evaluate(YYZ,s)=(Ydq raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M(Ps & Ev)E.
destruct(Ya4j raised _ _ _ _ _ _ _ _ _ _(proj1 M)
(Yhw(strlit "acct_is_empty")eq_refl) (reached_root _ _)E)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite(proj1 M)in Lookup.
pose proof(YbP 5(strlit "acct_is_empty")eq_refl _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _(proj1 M)Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D & _ & Bt & _).
assert(Flow:YaU(Ydq raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in * end.
assert(U:mapped u)by exact(YP _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold YD;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(YgDq P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl & _).
assert(Ml:mapped last)by exact(YP _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal(@Yx F)Exit)|exact(f_equal(@memaddrs 64 F)Exit)|exact(f_equal(@be 64 F)Exit)|exact Pl].
Qed.

Import QaI Qac QfU QY QdH.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(YEu(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yigj raised(s t:state 64 F)msg key ret:
mapped s ->YD s child ->Yaj s child 112 msg ->
Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->
evaluate(YaF,s)=(Ydq raised ret,t) ->P s ->
(forall en fin v,reached YaF s(Yh guestFn_get_pre_state_account)en ->
Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->Yl v=Yl u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). }
destruct(YcQx raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Ycm3 raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YP _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YP _ _ _ _ Tail Mp)as Ml.
assert(Active:YD post child).
{ unfold YD in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbD _ _(@Yms F _)_ pre_read_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(YbpW raised post last ret Mp(conj Ppost Active)Tail)).
Qed.
End Caught.
End Qbr1.

Module QdEX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE Qbr QOE Qaqx QbXR Qan3 Qa0i QajW QY QU QrE Qa9S QcU Qic QaR QbK Qau Qai QA5 QQ QG QcQ Qad QJ Qbv Qag Qac Qab Qaa QaW Qaf Qao Qc5 Qb4r Qbo QaV QT QN Qap Qae.
Open Scope N_scope.

Import QaW QA5 QbK Qau QafO QY4 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import QBS Qa3h Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Qd1 Q7V QMe Qag QaI Qbv.

Import Q8O QY4.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).

Import Qbj0 Qdd QZ QavA Qbr1 QaI Qjn QfU Qwd QdH.
Import Q7X QW1 Qbn Qko Qj7 Qan3.
Import QlO Qa7.
Local Opaque evaluate Yi guestAst Yh.
Theorem YkDv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower YaX en msg packet ->reached QG.entry_call start YaX en ->
evaluate(YaX,en)=(Ydq raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
YG fr ->scratchStart<=w2n cursor<w2n fr ->YgE en fr cursor ->YdS(w2n cursor)(globals en) ->YD en fr ->Yaj en fr 112 msg ->Yj en msg 8=Word te ->Yj en te 152=Word(n2w 0) ->Yj en msg 24=Word(n2w 0) ->Yj en msg 32=Word key ->Yb5 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid /\(forall a,watch a ->memory mid a=memory en a) /\Yj mid fr 112=Word msg /\commit_rows mid tx fence /\YgE mid fr cursor /\forall a,YaaX fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _(or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a /\YbZx fr a) \/YaaX fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a[->|[[A _]|(i & In & ->)]];[rewrite Yq by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite Yq by lia;lia. }
assert(Apart:forall a,high a ->YaCI fr a).
{ intros a[->|[[_ Loc]|(j & J & ->)]];[exact(YZP fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia. }
set(P:=fun s=>reg s /\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R & W & L & Rows0);split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(Yl t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy).
{ intros s((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,YaCI fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell(R & W & L & Rows0);split;[exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(YNQ s t bs tx msg fence first owns h h(proj1 R)_ Fr Rows0).
apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet(w2n stop-w2n packet)Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(YO5 raised en mid fr msg te val(proj1 M)Ev(proj1 Link)(proj2 Link)Env NoAuth Run)
as(site & last & v & To & Frame & Body & Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(YP _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R & W & H & C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _(or_introl eq_refl))(proj2 Link)).
- apply(Yevp en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(Yigj P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev)_
(eq_trans(f_equal(fun z=>Yj z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Key)
Body(Same en site Frame(conj Init(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows))))_).
- destruct Link as(Dom & L);split;[rewrite(proj2 Ms);now rewrite <-(proj2 M)|exact(eq_trans(f_equal(fun z=>Yj z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read(Rx & W & Cellx & RowsX).
pose proof(Yn _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o & ls & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaN _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl))QavA.pre_getter_checked D U Pa Nib Sponge Bl O
(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Before Sub(ex_intro _ key(conj Addr Query))Updates Rx RowsX)as(RowsF & Rf & Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a(w2n cursor)D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia)Read ltac:(lia)Room Sub Addr Query Rx).
Qed.
End QdEX.

Module QbKG.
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
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import SourceSemantics Parameters.
Import Qfc QLw Qft Qj7 Qap QbK QG QQ Qab Qa8 Qaj QbB QZ QDD.
Import extra.
Theorem Ygt8 input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yax after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
YgE after child(rec+n2w 103)%w.
Proof.
intros D start At(Record & Active & other & Current & Gap)Cur.
rewrite Cur in Current;injection Current as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yks _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x & Open & Call).
pose proof(YN _ _(proj1 M)_ _ Open)as Cx.
change(child_run YnZ x Y8Y after)in Call.
unfold YnZ in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Y8j L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Y8j Lookup)as ->.
assert(Visit:reached QG.entry_call start YfI entry)by(eapply reached_child;[exact Open|unfold YnZ;eapply bound_run;exact Enter]).
destruct(YeD input ctxt s0 k _ _ entry(strlit "ev")D Visit ltac:(cbn;auto))as(parent & Parent).
pose proof(YeD input ctxt s0 k _ _ entry(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,Y8j in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye4 msg(eq_sym Shape))as[m ->].
assert(Kind:Ya entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:Ya entry(strlit "msg")m)by(reflexivity).
destruct(YbeZ entry _ parent(n2w 0)m _(path_mapped _ _ _ _ M Visit)Parent Cont Kind Msg Body)
as(c & r & Ret & Ac & Cr & Bound & Cells & Fresh & Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as <-;rewrite Cur in Cr;injection Cr as <-.
apply YcnB;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QbKG.

Module QbeV.
Import QaH Qay.
Import Qadz QdEQ.
Import QdER Qbh.
Import Qih Q4t QpP.
Import QawS.
Import QlO.
Import QabH Qdd.
Import QdI QaD Qaz Qlv Qbpr QcKX.
Import QdEW QMA.
Import QaW Qau QhJ ProtectedGlobal Qah Qa2.
Import QSw QmN QsJ Qb1 QaCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qft QdE Qfc Qa8 QaQ QaDL QhK Qic QaR QhX Qv9 QaA QbC Qas QgA Qad QsS Q4L QY Qab QZ Qbo QfG Qae Qai Qcx Qaj QT QN QU.
Import QaO Qar Qbm QaG Qbf Qkj QcU.
Open Scope N_scope.


Import panLang.
Import Qagy QIZ QaH5 Qh5 QaM QcQ Qdy QaV QaE Qcl Qiu Qdp QcV Qc5 Qag Qaq QdH QAE Qjn Qde.
Import QdEX QdZ Qao QfV Qcs Qan QaR Qas Qbq.
Local Opaque evaluate Yi guestAst.
Import QW1 Q7X Qbn QbKG Qko Qj7.
Import QM3 QagQ QMG Qcf QdX.
Import QZf QbXA Qady.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yelv:=forall s ls rt fr mid,
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
reached creation_body entry YeY s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ycl,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower Yax after msg packet ->reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")fr ->Ya after(strlit "msg")msg ->
opened_child_layout after fr ->Ylw after fr ->Yj after fr 112=panSem.Word msg ->
Yc8 after fr msg ->reg after ->commit_rows after tx fence ->
Yj after msg 24=Word(n2w 0) ->(exists key,Yj after msg 32=Word key /\Yb5 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,Y1K after p u fr r ->reached Yax after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>YaX ->Yj u msg 104=Word(n2w 0) ->
p=driver ->~Yy1 u ->~YzB u ->YbWy u fr ->Yj u fr 16=Word(n2w 0) ->YmD owns u ->YeYT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import QaKj QcKW.
Theorem YgDl input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->Yj entry msg 24=Word(n2w 0) ->
(exists key,Yj entry msg 32=Word key /\Yb5 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,Yj entry msg 16=Word sender /\Yb5 20 owns sender) ->
watch(msg+n2w 48)%w ->Yavn entry msg fence ->(forall a,YO6 msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
YbH bs tx log bo arr floor ->
Ybt entry log ->
(forall s,caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
YdpO entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
Yelv entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
YdpK entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero(key & K & Query)W16(sender & SCell & SQ)W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(YbQ creation_body entry YeY s _ _ Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower Ycl call msg packet).
{ destruct Origin as(site & ls0 & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=Yag owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len[B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G & Cat);split;try exact Cat.
- exact(Yd4 x bs tx msg fence first owns wide Down G).
- exact(Yd4 x bs tx msg fence first wide owns(fun b len O=>or_introl O)G). }
assert(Below:forall h,Yo call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(YgQ3 input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(Yn _ _ _ _ _ _ Root Inside)Ev Time Name Room Span Below(proj1(Lift call)R)_).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h(table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(YNQ call after bs tx msg fence first owns h h(proj1 R)_ Frame AtCall).
apply Includes;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle(proj2(Lift after)Init)AfterRows ltac:(unfold Yj;rewrite(Wa _ W24);exact Zero)ltac:(exists key;split;[unfold Yj;rewrite(Wa _ W32);exact K|exact Query])Wa)as Writers.
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite Yq by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence /\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\YgE st fr cursor /\Yge st fr /\Yj st fr 16=Word(n2w 0)).
assert(InitialStack:Yge after fr /\Yj after fr 16=Word(n2w 0)).
{ destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YbsX input ctxt s0 k lower after D U1 P1
(Yn _ _ _ _ _ _ Ra(YpP after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold YD in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;split;[exact Stack0|].
exact(YbIp input ctxt s0 k after fr D(Yn _ _ _ _ _ _ Ra(YpP after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(Ygt8 input ctxt s0 k after fr rootRec D Ra Layout RootCur)InitialStack)))).
refine(YgQI True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(Yl y));now rewrite E.
- intros x y hp Reg Frame0(Gl & Cells0) (Qx & NameX & LogsX & StackX & HeightX);split.
+ refine(YNQ x y bs tx msg fence first owns hp hp(proj1(proj2(Lift x)Reg))_ Frame0 Qx).
apply Includes;left;left;left;unfold Ybp;right;right;right;right;right;auto.
+ split;[now rewrite Gl|split;[|split;[exact(Yg8M x y fr rootRec RootRecord RootGap StackX Gl(Cells0 rootRec NameX))|]]].
2:{ rewrite <-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(Yaoa fr rootRec _ RootRecord RootGap(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl))))as Above.
intro Same;rewrite Same,Yq in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(YtZ x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite Yq in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st(_ & _ & _ & S)_;exact S.
- intros st ptr(_ & NamedRec & Fresh & _)_ H;rewrite NamedRec in H;injection H as <-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YdwW st fr cursor ltac:(lia)Fresh).
- intros a A;destruct(Cover a A)as(b & len & O & Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=YaX))as[->|Remaining].
+ destruct(Ydtp entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_ & _ & Env & Empty).
destruct Kind as[(_ & Eq & raised & v & ->)|([Bad|(Bad & _)] & _)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start YaX u)by(exact(Yn _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower YaX u msg packet).
{ destruct Oa as(site & ls0 & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Ru)as Mu.
destruct Layout as(Record & Active & rec & NameRec & GapRec).
destruct(YFU start u(evaluate_decls_functions _ guestAst s0 D)Ru)as(_ & current & NameCur & fp & sp & Fp & Sp & Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as <-.
rewrite RootCur in NameRec;injection NameRec as <-.
destruct(StartRows(or_introl eq_refl))as(RowsU & NameU & FreshU & StackU & HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(YbD _ _(@Yms _ _)_(proj2 depth_frame_keys)u z _(proj1 Mu)Ex);exact NameU. }
assert(Order:YdS(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\Yj z fr 112=Word msg /\commit_rows z tx fence /\YgE z fr cursor /\forall a,YaaX fr a ->memory z a=memory u a).
{ destruct B as(Rz & W & L & Qz & LogsZ & Fields).
pose proof(Yen5 u z fr raised v(proj1 Mu)StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ(conj StackZ(eq_trans(Fields _(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl)))HeightU)))))_)));intros _ Bad;discriminate Bad. }
refine(YkDv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room(fun a W=>conj(Low a W)(Before a W))Includes Cover Record ltac:(lia)FreshU Order _ _ _ _ _ _ Query(proj2(Lift u)G)RowsU).
* unfold YD;now rewrite Gl.
* split;[exact(Yca u fr 112 Mu Record ltac:(lia)eq_refl)|unfold Yj in *;now rewrite Mem].
* unfold Yj in *;now rewrite Mem.
* unfold Yj in *;now rewrite Mem.
* unfold Yj;rewrite Mem,(Wa _ W24);exact Zero.
* unfold Yj;rewrite Mem,(Wa _ W32);exact K.
+ assert(Code:Yj u msg 104=Word(n2w 0)).
{ unfold Yj;pose proof(WatchEnv _(or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
* apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong & _)|(_ & v & ->)];[contradiction|].
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)
(Yn _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:Ye0S bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(YfKS entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead & LogsHead & Height & ActiveHead & HeadLink).
assert(TargetOwned:YmD owns u).
{ intros ev0 A;unfold YD in A,ActiveHead;rewrite ActiveHead in A;injection A as <-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0 & os & fs & warm & Ptr0 & Al0 & Max0 & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Bounds _ _ Owned)as(_ & _ & Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(Yy1 u))as[Stopped|ActiveRoot].
- exact(YiLT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex(proj2(Lift u)G)).
- destruct(classic(YzB u))as[Matched|Different].
+ destruct(YaQ YI driver u)as(cost & Work).
exact(proj2(YkDw u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work(proj2(Lift u)G))).
+ exact(YkDt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (Yn _ _ _ _ _ _ Ra To)Mu Owned Room Before Ex Tmath
(fun en fin rv=>Yb1e input ctxt s0 k en fin pl rv D Digit)
(Includes _ _(or_introl(Ykg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>Yjc2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Yax after
D U P Nib Sponge Bl Arr Floor Oa Ra Room(fun x X=>conj(Low x X)(Before x X))Includes Cover
en fin val target ev0 rec0 origin(Yn _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold YD in A,ActiveHead;rewrite ActiveHead in A;injection A as <-;unfold Ybh;rewrite Height;reflexivity)
StackHead Restore(SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr & W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
* destruct Kind as[(Wrong & _)|([Wrong|(-> & NQ & Active & Fr & Empty & rec & Cur0 & Low0 & Gap)] & v & ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)
(Yn _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower(Yh guestFn_frame_start)u msg packet).
{ destruct Oa as(site & ls0 & rt0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached(Yh guestFn_frame_start)u(Yh guestFn_move_ether)x ->Ybt x log).
{ intros x Visit;refine(YlK creation_body entry _ x log(proj1(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root))ltac:(split;reflexivity)_ Journal).
exact(Yn _ _ _ _ _ _ Inside(Yn _ _ _ _ _ _ OpenPath(Yn _ _ _ _ _ _ To Visit))). }
assert(Target:Yj u msg 32=Word key)by(unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QMq.YMo u bs tx msg fence first).
{ exists sender,owns;split;[unfold Yj;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU & CurU & LogsU & _).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n fr /\YgE u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(YfLa input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou(Yn _ _ _ _ _ _ Ra To)Room(fun a W=>conj(Low a W)(Before a W))Includes Cover(ex_intro _ key(conj Target Query))Active Fr(StartLink I eq_refl)Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/Ya0u fr a).
assert(ActionsFields:YcNc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Logs).
split;[|exact Logs];split;[exact Rt|intros a[Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(YcCm fr rec a Fr Gap Field))]]. }
assert(SeedStart:YYH u fr(w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YdwW u fr cursor ltac:(lia)LogsU). }
destruct(YkEw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a[Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)])Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _(or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl)ActionsFields))))Ex Tmath(proj2(Lift u)G) (fun _=>SeedStart))as(Gr & W & Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as <-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap(bank & Bank & SavedCell)Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)(Yn _ _ _ _ _ _ Ra Dp))).
destruct(Ydtp entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap & _ & Env & Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:YdJ fr)by(apply YkS;rewrite <-(proj2 Md);apply(Yca depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:Yzg handler).
{ apply Snap;rewrite <-Gl;refine(Yaq1 depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(Active:YD handler fr).
{ unfold YD;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:Yj handler msg 48=Word bank).
{ unfold Yj in *;rewrite(Kept _ W48);exact SavedCell. }
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YkEn start handler done lower fr msg bank(ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet(w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))
(Yad _ _ _ D)U1 P1(Yn _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(YaN _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final & Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End QbeV.

Module QbgI.
Import Base.
Import words.
Import panSem.
Import QY Qdp QaR.

Import QMq.
Import QX0 Qh5.
Lemma YaRA {F}(s:state 64 F)bs tx msg fence first(owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
YZ s bs tx msg fence first current ->Yb5 20 current key ->
YMo s bs tx msg fence first ->
exists(both:word 64->N->Prop)sender,let wide:=fun b len=>owns b len \/both b len in
YZ s bs tx msg fence first wide /\Yb5 20 wide key /\
Yj s msg 16=Word sender /\Yb5 20 wide sender.
Proof.
intros current Tables(Fit & Cover) (sender & region & Cell & (SFit & SCover) & SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(Yd4 s bs tx msg fence first _ _ _
(Yp6 s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+ intros a W;destruct(Cover a W)as(b & len & R & C);exists b,len;unfold current in R;tauto.
+ intros a W;destruct(SCover a W)as(b & len & R & C);exists b,len;tauto.
Qed.
End QbgI.

Module QCk.
Import QOH.
Import Qih Q4t QpP.
Import QSw QmN.
Import QaR Qdp.
Import QavA QaKj QbdD Qac QdI QIr QaD Qa0i Q8O QbrZ.
Import Qbbb QW1 QamX QRV QajW Qag.
Import panLang.
Import Qa9T QbeV.
Import QMJ QZ QY.
Import string.
Import mlstring.
Import QU.
Import QrE Qa3h.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition YbXb msg tx log buf dir floor fence first base(watch:word 64->Prop):=
forall en mid val packet stop,
let child:=Yh guestFn_process_create_message in
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
Ya en(strlit "msg")msg ->Yj en msg 24=Word(n2w 0) ->Yavn en msg fence ->YdpJ en bs tx msg fence first owns ->registered en ->
forall key(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
Yj en msg 32=Word key ->YZ en bs tx msg fence first protected ->
Yb5 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
YelA en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(Yelv en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QBS QakR Qaj Qh5.
Import QMq QSY QbgI.
Definition YCG {F}(s:state 64 F)bs tx log msg fence first owns:=
YdpJ s bs tx msg fence first owns /\Ybt s log /\Yavn s msg fence /\Yj s msg 24=Word(n2w 0) /\Yyg s msg /\YMo s bs tx msg fence first.
Lemma Ybdj {F}(s t:state 64 F)bs tx log msg fence first owns:
Yl t=Yl s ->YCG s bs tx log msg fence first owns ->YCG t bs tx log msg fence first owns.
Proof.
intros E(Rows & J & Env & Z & Loc & Sender);split;[exact(YihU s t bs tx msg fence first owns E Rows)|].
split;[change(Ybt(Yl t)log);now rewrite E|].
split;[apply(YbF4 s t msg fence Env);intros;now rewrite(f_equal(@memory 64 F)E : memory t=memory s)|].
split;[unfold Yj in *;now rewrite(f_equal(@memory 64 F)E : memory t=memory s)|split;[|exact(YaPv s t bs tx msg fence first E Sender)]].
apply(YKz s t msg);[unfold Yj;now rewrite(f_equal(@memory 64 F)E : memory t=memory s)|exact Loc].
Qed.
Import QCM Qaz.
Theorem YijH input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\YA b len a) ->
YbH bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
YbXb start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
YbEV start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>Y0W en bs tx msg fence first(Yag base packet stop) /\YuE en tx fence /\Ybt en log /\Yavn en msg fence /\Yj en msg 24=Word(n2w 0) /\Yyg en msg /\YMo en bs tx msg fence first)
(fun st packet stop=>YCG st bs tx log msg fence first(Yag base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered[[-> ((KeyRegion & Target) & InitialStorage & InitialNames & Env & Zero & Loc & SenderSeed)]|(-> & Named & Seed & Names & Env & Zero & Loc & SenderSeed)]Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(YaRA en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YaNL en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YuE mid tx fence /\Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YcN0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
* apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(YbF4 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YKz en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(YbW3(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a(or_introl W))].
exact(Yd4 mid bs tx msg fence first wide owns(fun b len R=>or_introl R)Final).
- destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(YaRA en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(YJh & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/YJh b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YJh TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YaNL en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YH)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\YA b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia]. }
assert(BroadKey:YafA en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd4 en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr & Cat) & W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(Yd4 mid bs tx msg fence first protected owns(fun b len O=>or_introl O)Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YaNg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(YlK(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YNH u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Ybxo u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaN _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->Yar2 t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(YaIq en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(Hashed:Ydpz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YgQL en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Ye1M input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(YgDl input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names(fun s Path Cut=>YfKY en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce(conj TargetTables(proj2 Init)))Replay Opened). }
assert(Calls:YcjU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YgQU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yad _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(Yj99 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen _ _ Named(proj1(proj1 Seed))Mark(YfZN en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls(conj TargetTables(proj2 Init))).
+ exact(QbK.YeD input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+ intros s t fr Visit Exec;pose proof(YaN _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yh guestFn_process_create_message,en)))<=clock(snd(evaluate(QaQ.Ycl,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QA5.YbmS start s t _ fr lower M(Qau.Yad _ _ _ D)
_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).

Qed.
End QCk.

Module QaH6.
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
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import QaNu QDI Qcg QfO Q4I.
Import QaZ Qbz QaC Q49 QxU.
Example settled_output_route:unique_route[binding_tail](Ya3x "used_before_refund")Ydd Yex.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YktE {F}(start s:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yex s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,Ya s(strlit "out")out /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64 /\YjF(Ykk(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(Ye9 _ _ _ _ _ _ settled_output_route(proj1 M)Site)as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YoS _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in *.
assert(W:reached QG.entry_call start Ybe en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(YCf en z val C Returned)as(out & -> & Heap & Room).
destruct(YkOh start en z lower out M B Prior Saved W Time Returned)as(b & Hb & Gap & Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as <-.
pose proof(YcX8 _ _ _ Returned)as Earlier.
destruct(YedI start en(lower+1)M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b & h & _ & Hp & _ & Top).
rewrite Heap in Hp;injection Hp as <-.
exists out;split;[apply YaS|split;[exact Gap|split;[exact Fit|exact(Ye1z en z out C Heap Top Returned)]]].
Qed.
End QaH6.

Module Qc5V.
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
Import Qch QcR.
Import QOi Qkr.
Import QSo QPw QgF Qbk QaU Qbi QbN Qbz QaN.
Import QOq QaH6 QJa QarF Qbdh.
Theorem YktH {F}(s u:state 64 F) (out:word 64):
mapped s ->YjF(Ykk(w2n out+96))s ->
reached YbZ s Yaeu u ->
exists dst,eval u(YaIh(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & Root & Bad & Shapes & Ex).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p & x & Read & Seen & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YbwW _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YbwW p=YbQH)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(Ye9U _ Eq)as(rest & -> & Off).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YaLa=Some ?val |- _=>
destruct(Yg9V s x out _ val M Floor Seen V)as(data & -> & Older & Hi)end.
destruct(Ya5 _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaT _ _ Ex YalP(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YN _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YalP,_)=(None,?z) |- _ =>
destruct(YcU _ _ _ _ Zero)as(v & [= <-] & ->)end.
destruct(Ya5 _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YahV ?st _ _=>assert(Init:YaEq st data)end.
{ exists 0;split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YaEq ?st _=>destruct(YeVS st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i & D & I & Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YbgW u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(YaT _ _ Ex tail st Yaeu u
ltac:(eapply Ye5;[|exact E1];exact(YN _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
End Qc5V.

Module Qcv3.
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
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import Qc5V QPw QOi QOq Qbdh QaH6.
Lemma YkyB {F}(s:state 64 F) (out:word 64)frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s -> YjF(Ykk(w2n out+96))s ->
YJ p(strlit "lst_new")args ->
YcC YbZ s(fun st=>holds frame(memory st))p(strlit "lst_new")args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached YbZ s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yo8 _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re eq_refl)as(hp & Heap & Old & Limit).
apply(holds_local frame(memory en)(memory v));[|exact Live].
intros a Owned;exact(YavT en v hp r a(path_mapped _ _ _ _ M Re)Heap Limit
ltac:(pose proof(Low a Owned);lia)E).
Qed.

Theorem Yk9D {F}(s:state 64 F) (out:word 64)frame:
mapped s ->YjF(Ykk(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->Ygsp s frame ->
(forall p,List.In p(invariant_sites YJq YbZ) ->YaQR p=true ->YaQO p=false ->
YdX YbZ s(fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites YJq YbZ) ->YbNp f=true ->YJ p f args ->
YcC YbZ s(fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older(Writes & Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=Yaev))as[->|Other].
+ intros u r v At Live Run Flow;destruct(Yg9T s u out M Floor At)as(hp & Ptr & Bound & Cap).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(YaWZ u v _ _ _ a r(path_mapped _ _ _ _ M At)
(Ybc _ _ _(n2w 8)Ptr)_ Run))).
rewrite Yq by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(classical_dec(p=Yaeu))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(YktH s u out M Floor At)as(dst & Addr & Bound).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(YaWZ u v _ _ dst a r(path_mapped _ _ _ _ M At)Addr ltac:(lia)Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(YkyB s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End Qcv3.

Module QXf.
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
Import Qak QY QcJ QZ.
Local Opaque Ya7.
Lemma Yb8b {F} high(s:state 64 F)j dst:
Ya s(strlit "index")(n2w j) ->eval s(YOx high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo 32=panSem.Word arr /\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn[YOx List.app eval extra.OPT_MMAP]in V;rewrite Id in V;
destruct(eval s(Ya7(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(YjYe _ _ _ A)as(bo & Bo & Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as <-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w in V;injection V as <-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End QXf.

Module Qa4B.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QM7 QXf QPQ QAG QjH Qde Qdv Qaa.
Local Opaque guestAst Yi Ybe Yex.


Import Qak QJa QA4.
Example receipt_keeps_block_name:keeps_key(strlit "bo")YnH YbZ=true.
Proof. vm_compute;reflexivity. Qed.
End Qa4B.

Module QaG4.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QM7 QXf QPQ QAG QjH Qde Qdv Qaa.
Local Opaque guestAst Yi Ybe Yex.
Import Qa4B QalD QM7 QCv Qqh Qaw1 QJa Qyg Qzn Qqz QgF QZ Qbv QcI.
Local Opaque guestAst Yi Ybe Yex.
 
Example field_store_sites:YeS YamP YbZ=
[panLang.Store(YOx false)(YTE false);panLang.Store(YOx true)(YTE true);
panLang.Store(YOx false)(YTE false);panLang.Store(YOx true)(YTE true)].
Proof. vm_compute;reflexivity. Qed.
Lemma Yes8 {F}(s w:state 64 F)a e:code s=Yi ->reached YbZ s(panLang.Store a e)w ->
YamP(panLang.Store a e)=true ->exists high,a=YOx high /\e=YTE high.
Proof.
intros C At Mark;pose proof(Yc9 YamP YbZ s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
 
Lemma Yes3 {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=Yi ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ya caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->Yes2 caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(Yes8 caller w a e C At Mark)as(high & -> & ->).
assert(Iw:Ya w(strlit "index")(n2w j))by(unfold Ya;rewrite(Yc3Q high caller w C At);exact Id).
destruct(Yb8b high w j dst Iw D)as(b & p & B & Cell & ->).
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as <-;unfold Yj in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as <-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !Yq in E by lia;lia.
Qed.






 
End QaG4.

Module Qck0.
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
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import Qc5V QPw QOi QOq Qbdh QaH6.
Import Qa4B QSo QXf QAG QPQ QOl QaG4 Qzn QaJb QalD.
Definition YdP6 {F}(s:state 64 F)frame:=forall high u dst,
reached YbZ s(Store(YOx high)(YTE high))u ->
eval u(YOx high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem YkyC {F}(s:state 64 F)frame:
code s=Yi ->YdP6 s frame ->Yb8e s frame ->
forall p,List.In p(invariant_sites YJq YbZ) ->YaQR p=true ->p<>Yaev ->
p<>Yaeu ->YaQO p=false ->YdX YbZ s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:Ya9W p=false)by(destruct(Ya9W p)eqn:Test;[apply Ye9Z in Test;contradiction|reflexivity]).
assert(El:YaRU p=false).
{ destruct(YaRU p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter YaRU(invariant_sites YJq YbZ)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter YeoJ(invariant_sites YJq YbZ))).
{ apply filter_In;split;[exact In|unfold YeoJ;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- & Member).
intros u r v At Live Run Flow;cbn[fst snd]in *.
apply(holds_local frame(memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _ <-;reflexivity].
destruct(YbN2 s u a e value C At Member V)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _ <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as <- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(YeUE false s u frame dst C Slots At A addr Own).
- exact(YeUE true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End Qck0.

Module Qc5W.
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
Import QAc Qa8 Qfs QaM Qci Qbu Qag Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.
Import QaJb QaCf QcN Qbe Qti Qabg QcgR Qbv Qd1 Qyb QaF Qak Qgk QAG.
 
Import Qzn Qbv7 Qck0 QOl.
Lemma Ykys {F}(s:state 64 F) (out:word 64)frame p args:
mapped s ->YjF(Ykk(w2n out+96))s ->YaxP s out ->
YeuX frame(w2n YF)(w2n out) ->YJ p(strlit "encode_receipt")args ->
YcC YbZ s(fun st=>holds frame(memory st))p(strlit "encode_receipt")args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached YbZ s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct(YbGa s out M Floor _ Re)as(hp & H & Low & Hi).
pose proof(YaNG s M _ Re(proj2 Sponge))as Actual.
apply(holds_local frame(memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom & Top).
exact(Ybq2 _ v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YeqJ u args ls rt err v Cu Enter E).
Qed.
Theorem YkyG {F}(s:state 64 F) (out:word 64)frame:
mapped s ->YjF(Ykk(w2n out+96))s ->YaxP s out ->
YeuX frame(w2n YF)(w2n out) ->YdP6 s frame ->Yb8e s frame ->
(forall p f args,List.In p(invariant_sites YJq YbZ) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
YJ p f args ->YcC YbZ s(fun st=>holds frame(memory st))p f args) ->
Ygsp s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(YkyC s frame(proj1 M)Fields Slots)|].
intros p f args In Writer Other Here;unfold YbNp,receipt_writers in Writer.
apply existsb_exists in Writer as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k[strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In(or_introl eq_refl)Here).
- contradiction.
- exact(Ykys s out frame p args M Floor Sponge Window Here).
- exact(Yky0 s frame p args(proj1 M)Slots In Here).
- exact(Mutators _ _ _ In(or_intror eq_refl)Here).
Qed.
End Qc5W.

Module QaUF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaL QJ Qaf QN QJa Qcv3 Qbdh Q1t Qat QZ Qah QgF QjH Qyb Qbv Qdg QfC Qao Qak Qab QcI QcN QcG Qac Qc5W QCv Qbv7 QOl Qan Qck0 QPQ QaCf.
Open Scope N_scope.
Local Opaque evaluate.




Definition YjQL {F}(s:state 64 F)frame :=
YdP6 s frame /\
forall p f args,List.In p(invariant_sites YJq YbZ) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
YJ p f args ->YcC YbZ s(fun st=>holds frame(memory st))p f args.
End QaUF.

Module QDU.
Import QaL.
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

Import QwL QM6 QfB QLD Qqq ProtectedGlobal Qa2 Qah QaJ QaF.
Local Abbreviation body:=(Yh guestFn_lst_push).
Import QbCR.
Definition Ycx9 {F}(s:state 64 F)(hp:word 64)bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w /\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO t bo arr pl rows n bs cell.




Definition Yk7D {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,Yo s hp /\w2n hp<=w2n Yy /\16*cap<dimword 64 /\count<=cap /\
YfF s l data count cap /\forall c,cells c ->exists read,
Ycx9 s hp bs pl rows n bo arr c read /\
(forall off,List.In off[0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End QDU.

Module QYK.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaF Qak QY Qan QbG Qbi QgF QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QDU Qb7 QW3 ProtectedGlobal Qa2 Qah QaJ QaL.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)YwG)Yhc=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yky2 {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
Ycx9 s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Ycx9 t top bs pl rows n bo arr cell read.
Proof.
intros(Below & Count & Frame)Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition Yc3C {F}(s:state 64 F)bo arr pl rows n bs cell l(read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yaj s bo 40 l /\
read(bo+n2w 40)%w /\YC1 s l read /\
exists hp,Yo s hp /\Ycx9 s hp bs pl rows n bo arr cell read.

Lemma YgKY {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yaj s bo 40 l ->
YC1 s l read ->Yo s hp ->evaluate(YwG,s)=(None,t) ->
exists top,Yo t top /\w2n hp<=w2n top.
Proof.
intros M Bo(Dom & Ptr) (old & data & count & cap & H & Words & Pos & Size & Head & (End & Limit) & _)Hp Run.
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(YaxN false s pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt s _ _ _(Ydy s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base & Len & K).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YbiO(YR9 s l)z l hp count cap 8 rv M Hp Limit ltac:(lia)Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
destruct(YcU _ _ _ _ Step)as(value & _ & ->).
set(stop:=if count<?cap then hp else Yaa hp(n2w(8*cap*2)))in *.
exists stop;split;[unfold Yo;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(Ybi _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem YgKX {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->Yc3C s bo arr pl rows n bs cell l read ->
evaluate(YwG,s)=(None,t) ->Yc3C t bo arr pl rows n bs cell l read.
Proof.
intros M(Bo & Slot & R & Live & hp & H & Reads)Run.
destruct(YgKY s t bo l read hp M Bo Slot Live H Run)as(top & T & Grow).
destruct(YbM2 s t bo l read M Bo Slot Live Run)as(New & Keep).
assert(Keys:forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(YbD k _(Ybw k 5)YwG(All k In)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[rewrite Keys by(unfold Yhc;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom & V);split;[now rewrite D|unfold Yj;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(Yky2 s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End QYK.

Module QBR.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaF Qak QY Qan QbG Qbi QgF QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QDU Qb7 QW3 ProtectedGlobal Qa2 Qah QaJ QaL.
Import QYK QYl QYZ Qdf.
Definition Ya7Z {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
Yc3C s bo arr pl rows n bs c raw read /\Yaj s bo 72 stable /\
YC1 s raw(Ycyc bo stable) /\YC1 s stable read.

Lemma YkqG {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->Ya7Z s bo arr pl rows n bs c raw stable read ->
evaluate(YwG,s)=(None,t) ->Ya7Z t bo arr pl rows n bs c raw stable read.
Proof.
intros M(Raw & Slot & Peer & Stable)Run.
pose proof(YgKX s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo & RawSlot & _ & Vec & hp & H & _).
destruct(YgKY s t bo raw read hp M Bo RawSlot Vec H Run)as(top & Top & Grow).
destruct(YbM2 s t bo raw _ M Bo RawSlot Peer Run)as(Next & Keep).
assert(Credit:YaG(w2n hp)(globals t)).
{ destruct Next as(last & data & count & cap & L & _ & _ & _ & _ & (_ & Limit) & _).
unfold Yo in L,Top;rewrite Top in L;injection L as <-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold Yj;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(YlCD s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem YkqA {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->Ya7Z s bo arr pl rows n bs c raw stable read ->
evaluate(YtP,s)=(None,t) ->Ya7Z t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u /\Ya7Z u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(YaCD I _ YwG eq_refl _ _ s t(conj M Live)Run).
- intros u Inv;exact Inv.
- intros u z(Mu & Pair)E;exact(conj(YP _ _ _ _ E Mu)(YkqG u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QBR.

Module QVw.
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
Import QVp QEu Qkb Qbu QaJb QWT QOq.
Import QbNU Qabg QPQ Qb8W Qti QMN QOl.
Import QfB QbCQ.
Import QbCR Qid Qak QwL QAG.

Import Qd1.
Definition YaJB stable tail:=DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)(Seq(YadV stable)tail).
Definition Yded stable:=match filter Ybwz(invariant_sites YJq(Ybjq stable))with
|[DecCall _ _ _ _(Seq _ q)]=>q|_=>Skip end.






Definition YkK3:=List.firstn 2 QVp.residual_stores.
End QVw.

Module Qc5X.
Import QDU.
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
Import QVp QEu Qkb Qbu QaJb QWT QOq.
Import QbNU Qabg QPQ Qb8W Qti QMN QOl.
Import QfB QbCQ.
Import QbCR Qid Qak QwL QAG.
Import QVw Qwk Q1G QYR QQ Qd1 Qbv.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(Ybjq stable).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached YbZ caller stable_push x else x=caller.
Hypothesis Pl:w2n YF<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:YbY x Yc3 Yc2 YF.
Hypothesis Fields:forall q,List.In q YkK3 ->YdX root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/ f=strlit "clear_account_preserving_balance") ->
YJ p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x(YaJB stable(Yded stable))s ->inv s ->
eval s(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l) ->Yk7D s l bs pl rows n bo arr cells.




End Walk.
End Qc5X.

Module QaVt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDU.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.
Import Qwk QXY QLu Qa8 QCv Qdv Qbt QeK QbJ QaB.
Import QVp.
Import QbNU.
Import Qc5X QVw QbCR QaRg QZ3 Qcx QEu QPQ QAG QWT Qak QaJb QOl QSi.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).










End Settlement.
End QaVt.

Module QTt.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.

Local Opaque evaluate Yi guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Theorem Y5q {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=Yi ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s /\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as <-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & t & Edge & Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(Ye5 _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+ destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(YaT mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+ destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QTt.

Module QY5.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=Yi ->reached YwG s q u ->YOu q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site YOu outside_transaction child=true).
{ pose proof(YaT _ _(proj1 raw_push_closed)child v q u(Ye5 _ _ _ _ C E)Off Next);congruence. }
unfold YwG in E;inversion E;subst;[eapply Yeh;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem Yktm {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->Yc3C s bo arr pl rows n bs c l read ->
reached YtP s q u ->YOu q=true ->Yc3C u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold YtP in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(YwG,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z)ltac:(lia)z(YP _ _ _ _ Run M)
(YgKX(dec_clock s)z bo arr pl rows n bs c l read M Live Run)Next eq_refl)end.
+ exfalso;match goal with H:evaluate(YwG,_)=(Some panSem.Continue,_) |- _=>exact(YfQ YwG eq_refl _ _ _ H)end.
Qed.
Local Opaque YaYB.
End QY5.

Module QLK.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Definition Ysc(p:prog 64):=match p with Seq(While _ row)_=>YOu row|_=>false end.
Definition YiAY:=enclosing_on_spine Ysc YOu outside_transaction(Ybjq false).
Definition YbTA:=match YiAY with Some(Seq _ tail)=>tail|_=>Skip end.
End QLK.

Module QXw.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.

Local Opaque evaluate Yi guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition Ycx0(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>Ycx0(Dec k sh e)(replace_spine b)
|Seq a b=>Ycx0(Seq a)(replace_spine b)
|DecCall k sh f args b=>Ycx0(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem Yatd {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as <-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[Ycx0]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[Ycx0]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[Ycx0]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End QXw.

Module QU7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Definition Yg9Z:=enclosing_on_spine Ysc YsL outside_transaction YbZ.
Definition YEr:=match Yg9Z with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
Yg9Z=Some(Seq YtP YEr) /\
replace_spine Ysc(Seq YtP YbTA)YbZ=Some(Ybjq false) /\
enclosing_on_spine YsL YsL outside_transaction YEr=Some stable_push /\
replace_spine YsL stable_site YEr=Some YaYB /\
excludes_site YsL outside_transaction YtP=true /\
excludes_site YsL outside_transaction(Seq(YadV true)(Yded true))=true /\
stable_push=YaJB true(Yded true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark YsL YEr))Yhc=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yg91 {F}(s t:state 64 F)q:code s=Yi ->
reached stable_push s q t ->YsL q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
destruct stable_loop_routes as(_ & _ & _ & _ & _ & Safe & Shape).
exfalso;enough(Off:excludes_site YsL outside_transaction child=true).
{ pose proof(YaT _ _(proj1 ProofBatch0082.QU6.exclude_stable_push)child v q t(Ye5 _ _ _ _ C E)Off Next);congruence. }
rewrite Shape in E;unfold YaJB in E;inversion E;subst;
[eapply Yeh;[exact(proj1 ProofBatch0082.QU6.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End QU7.

Module QaWe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDU.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr.

Import QqG Qti Qcu QbO QfC Qf1 QaS QaV QZ.
Import Qbzg QRH QbY Qan Qzn QaCf QMN.
Import Qwk QXY QLu Qa8 QCv Qdv Qbt QeK QbJ QaB.
Import QVp.
Import QbNU.
Import Qc5X QVw QbCR QaRg QZ3 Qcx QEu QPQ QAG QWT Qak QaJb QOl QSi.
Import QU7 QBR QU6 QaVt QLK QYK QWU QNt QaM.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End QaWe.

Module Qapv.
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
Import Qfd Qaz.
Import QbF0 Q9k.
Import Qlz QaeJ Qdh Qdm Qac.
Import Qcl.
Definition YDI {F}(sys:state 64 F):=forall target,Ya sys(strlit "target")target ->forall launch,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq launch ->
memory launch target=memory sys target ->YPk launch target.
Definition Ykhq {F}(start sys:state 64 F):=forall b first target,
reached QG.entry_call start YaW b ->reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->Y0G Yk9 b YqL first sys ->
Ya sys(strlit "target")target ->memory sys target=memory first target.
Theorem YcpD input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->Ykhq start sys ->YDI sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(Y9o input ctxt s0 k sys lower target D Sys Name T U P)as(b & B & From & Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ydsd Yk9 YqL b sys(path_mapped _ _ _ _ M B)From)as(first & First & Frame & Cases).
apply(Miss Ycq launch(Yn _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End Qapv.

Module Qcv4.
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
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Lemma YgOq {F}(s t:state 64 F)bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add[Ya7(strlit "bo")n;Var Local name]:exp 64)in *.
pose proof(Ydy s(strlit "bo")bo n Bo)as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(Yxb s _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(YbE _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(Ydg bo off n Fit Bound)Eq).
Qed.
End Qcv4.

Module QdEY.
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
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu QjN Qci Qbu.
Import Qwk Qly.
Import QaEa.
Import QaQG Qcx Qcv4 Qcv3 QaH6 QaL Qcg QiW QgF Qah QZ Qde Qdv.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(Yk8 bo arr pl rows n bs cells s /\YpD s bs bo arr).






End Pointer.
End QdEY.

Module QY6.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Lemma YliK {F}(s u:state 64 F)bo arr pl rows n bs c raw stable read ptr:
mapped s ->Ya7Z s bo arr pl rows n bs c raw stable read ->
caller_path YsL stable_push u YEr s ->
eval u(Ya7(strlit "bo")(YR8 true))=Some(ValWord ptr) ->
YC1 u ptr read.
Proof.
intros M((Bo & _ & _ & _ & hp & H & Foot) & Slot & Peer & Stable)Path Operand.
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
pose proof(Yatd YsL stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old & data & count & cap & Ho & Words & Pos & Size & Head & (End & Limit) & Sep).
unfold Yo in Ho;rewrite H in Ho;injection Ho as <-.
destruct(Yblh s u stable_site hp M H Limit At eq_refl)as(Credit & Keep).
assert(Keys:forall k,List.In k Yhc ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(YeSs k _(Ybw k 5)_ _ _ _ _ Path(proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top & T & Gain & TopLimit).
pose proof Peer as(h & pdata & pn & pc & Hpeer & _ & _ & _ & _ & _ & Psep).
unfold Yo in Hpeer;rewrite H in Hpeer;injection Hpeer as <-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold Yhc;cbn;tauto);exact Bo).
assert(SU:Yj u bo 72=Word stable).
{ unfold Yj;rewrite Keep by(apply(proj1(Psep _(or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(YNt u _ _ _(Ydy u _ _ _ CU)ltac:(rewrite D;exact(proj1 Slot))SU)as E.
change(eval u(Ya7(strlit "bo")(YR8 true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as <-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W & X & Y);unfold YfF,Yj;split;[|split];rewrite Keep;
try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old & Hdr & Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma Yg4G {F}(s:state 64 F)l P:
mapped s ->YC1 s l P ->YaDO s l P.
Proof.
intros M(hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
apply(YaWR s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine Ysc YOu outside_transaction YbZ=Some(Seq YtP YEr) /\
excludes_site YOu outside_transaction YEr=true.
Proof. vm_compute;split;reflexivity. Qed.
End QY6.

Module Qc5Y.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QlL.
Import Qei QOM Qti Qw8 QPX QSe Qct QcI QaS Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import QY6 Qcv4 QAG QaJb QaCf Qzn QRH QMN Qiw QJa QPw QOi QPQ Qd8 QbY Qan QfC Qdg QcG QarF Qyb Qbv.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(Yij word(memory s word)).










End Receipt.
End Qc5Y.

Module QaWf.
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
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu QjN Qci Qbu.
Import Qwk Qly.
Import QaEa.
Import QaQG Qcx Qcv4 Qcv3 QaH6 QaL Qcg QiW QgF Qah QZ Qde Qdv.
Import QdEY Qc5Y QCv Qan Qaj QkM Q4I.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(Yk8 bo arr pl rows n bs cells s /\YpD s bs bo arr).










End Pointer.
End QaWf.

Module QaW5.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QaVt QaWf Qc5Y QaWe QLK QVp QaM QBR QNt QY6 QOl QaL QQ.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End QaW5.

Module QPm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QhK QaA QcP Qsw Qrk Qbt QeK Qde Qi9 QgF QbR QqA Qm8 QaU Qbk QG QJ QQ Qau Qaa Qaj QaN Qai QU Qaw Qae Qac QY QiK Qly Qfy Qas QZ Qab Qa6 QaD Qa8 Qaz Qew QN QT Qaf Qb7 QgA QhW Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YagS {F}(site:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
Ya site(strlit "m")msg /\Yj site msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybz=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
YaR site bs tx msg fence first(fun b len=>
YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo /\len=Yc5 bo arr)) /\
YfN site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem Ygbo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(Ybe,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->Yk8 bo arr pl rows n bs(fun c=>c=ws)site ->
YagS site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
YaSO bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv(Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(YoV input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(YuZ input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)Ybz=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(YdGE start s lower M(Yad _ _ _ D)U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(YN _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(Yzl site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QPm.

Module QQR.
Import QOH.
Import Qih Q4t QpP.
Import Qbo QMq QSY.
Import QSw QmN.
Import Qwk QbC QrE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QhK QaA QcP Qsw Qrk Qbt QeK Qde Qi9 QgF QbR QqA Qm8 QaU Qbk QG QJ QQ Qau Qaa Qaj QaN Qai QU Qaw Qae Qac QY QiK Qly Qfy Qas QZ Qab Qa6 QaD Qa8 Qaz Qew QN QT Qaf Qb7 QgA QhW Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QPm QRh QP3 QaQG QNW QaLp QD6 QaR Qh5 Qdv QaW QqW QOS QbPu QGI Qah.

Import Qba Qar Qaq QeH.

Lemma Yakf {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
YaR s bs tx msg fence first(YOL regular lo arr) ->
YaR s bs tx msg fence first(YOL regular base arr).
Proof.
intros Low Hi(hp & old & fresh & warm & Ptr & A & Cap & Bs & Tx & Fence & Msg & End & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R & Apart);split;[exact R|].
intros b len d size[Reg|(-> & ->)]Seg;[exact(Apart b len d size(or_introl Reg)Seg)|].
pose proof(Apart lo(Yc5 lo arr)d size(or_intror(conj eq_refl eq_refl))Seg).
unfold YS,Yc5 in *;lia.
- intros b len[Reg|(-> & ->)];[exact(Bounds b len(or_introl Reg))|].
pose proof(Bounds lo(Yc5 lo arr)(or_intror(conj eq_refl eq_refl))).
unfold Yc5 in *;lia.
Qed.

Definition YhJx {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import QdI QBS QMJ Qiu Qan QdZ Qbn QCk QuT QNo QQ5 QyY QbK.
End QQR.

Module QaWg.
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
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QasN QagR QpZ Qly Qc1 QQn Qb0 Qmb QL1 Qb7 QSi.
Import Q9G QSd QgF Qah QeH Qba QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import words.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qab Qaa Qai Qam QL1 Qb0 QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qfd QgA Qa8 Q67.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk Qbu QaN Qav Qbs Qey.
Import QaLb Qem Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.
Import Qas.
Import panSem.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Import QD2 QaJd QcT QaG QbX.
Import QadV QSO QaUE QamY Qly Qn7.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QU Qau Qaj Qbi Qcw QaN Qdh Qb0 QrZ QmI Qwp QG6 QnZ QY Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QbJ.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV Qcx.
Import QaTl QasC QakZ Qame.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").

 
Theorem YiYQ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->Ya en(strlit "tx")decoded ->

evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path price YfP p(YdF false)m ->lower<=clock p ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
Yk4 en bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=Ymy(fun b len=>Yb79 bs pl rows n bo arr ts log buf decoded b len \/YcPu bs bo b len)key in
Ya p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
Ycs bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(Ymy(YoR bs pl rows n bo arr ts log buf)key)key /\
Ycs bs pl rows n bo arr ts log buf(Ymy(YoR bs pl rows n bo arr ts log buf)key)p /\
Yo en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\Yhf ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbZ6 start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YYb start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im & Tabs).
assert(Seen:reached Yar en(YdF false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YaCF start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old & Gap).
destruct(Y3r start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(Yf4P start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(Yjqx m bs pl rows n bo arr ts log buf _
(YbIb m bs pl rows n bo arr ts log buf _(YfME m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))
(YiSB start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)EnvRows ltac:(lia)BoArr ts log buf G)
KeyLo KeyBo))Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(YtK start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QaWg.

Module QaWh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpZ QaTS QaTl Qau4 QaR0 QGI QaRW QSO QpB Qa8 QaPY QQL QadV Qae9 Qasj Q3b QamY Qc1 Qae8 QJ Qaf QG QU QN QT Qcx QQ Qab Qaa Qaj Qau QEz QOe QaM Qkg QgF Qaz Qf8 Qaq Qm8 QZX Qqz QaUB Qao Qae Qad Qn0 Qam Qai Qan QaE Qb0 QaMX QaRh Qb4 QaD QbX.
Import QaN QQn QaUC QcR Qbk QbR QaU Q5p.
Import QaLp QgA Qar QD2 Qcb Qn7.
Import List.
Import words alignment.
Import lemmas.
Import QD2 QqY Qrc QdU Qc4 QeU Qnn QfW QfN Qcs Qan Qaj.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg.
Import QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qaw QbM QrB Qat ProtectedGlobal Qa2 QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h.
Import Q5p QasN QagR QQn.
Import Q9G QSd QgF Qah QeH Qba Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qab Qaa Qai Qam QL1 Qb0 QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qfd QgA Qa8 Q67.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk Qbu QaN Qav Qbs Qey.
Import QaLb Qem Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.
Import Qas.
Import panSem.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Import QD2 QaJd QcT QaG QbX.
Import QadV QSO QaUE QamY Qly Qn7.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QU Qau Qaj Qbi Qcw QaN Qdh Qb0 QrZ QmI Qwp QG6 QnZ QY Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QbJ.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV Qcx.
Import QaTl QakZ Qame.
Import QP3 QasC QaWg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment: first_before(Yfy "price")YeW(YdF false)=Some YfP.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yf4K input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yar x ->evaluate(Yar,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->
lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->w2n YF<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->
Yk4 en bs bo ->Yk4 e bs bo /\Yerb e bs arr /\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a /\
w2n YF<=w2n a /\w2n a+8<=w2n he /\Yo e he /\w2n he<=w2n Yy /\
forall q t,reached Yar en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YecV t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path price_before_environment)as(p & Head & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YiYQ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia)Mf Seed Low Sponge ltac:(lia)ltac:(lia)Rows ltac:(lia)ltac:(lia)Arr)
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(ToM:reached Yar en(YdF false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(Yn _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(Yn _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YiBZ input ctxt s0 k lower en D U P At Te)
as(be & actual & ben & Word0 & BenLo & BenHi & BeEnd & Loc).
set(a:=(be+n2w 32)%w)in *.
destruct(Loc _ _ ToP)as(BeP & Bo0 & Lbs & Lsk & Lj).
rewrite BoP in Bo0;injection Bo0 as <-.
pose proof(proj1 L)as(h & old & fresh & Ptr & Align & Cap & BsTop & TxTop & BsName & TsName & _).
destruct(YoV input ctxt s0 k out YfP p D Ro Site)as(owner & Owner & Sk).
rewrite BsName in Owner;injection Owner as <-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=Ymy(fun b len=>Yb79 bs pl rows n bo arr ts log buf decoded b len \/YcPu bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len[[[[[_ H]|[-> _]]|[-> _]]|[-> _]]|[-> _]];lia. }
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;left;split;[apply Qf8.active_key_region|exact H]. }
destruct(Yb6T input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia)BoP J Sponge ltac:(lia)Arr ltac:(lia)Fl ltac:(lia)Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le & Frame).
assert(Covers:reg(YE bs)(w2n bo-w2n(YE bs)))by(left;right;split;reflexivity).
assert(Inside:YA(YE bs)(w2n bo-w2n(YE bs))a)by(unfold YA;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA)ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput)ltac:(lia))as Kp.
pose proof(proj1 Le)as(he & _ & _ & He & _ & HeCap & _ & TsEnd & _).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(YjCf e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size(or_introl(or_intror Owned))Seg).
- split.
{ refine(YjqD e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia)Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first[split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X & Y & _ & _ & Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as <-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QaWh.

Module QbHj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qaa QU Qau Qai Qan Qaz QaD QY.
Import Qlz Qaqn Qagh QtX.
Import Qac.
Import Qbu.
Import QaM.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QbH Qxb QbGF Qa5o Qd5 Qah Qo4 Qqh Qb0 QaZ QG QQ QN QT QJ QaN Qai Qab QgF Qaa Qag Qa8.
Import alignment.
Import Qdm Qdh Qej QQM Qcv.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import words alignment.
Import QD2 QDw QqY Qrc QdU Qc4 QeU Qnn QfW QfN Qcs Qan Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz QaI Qcp QaL.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Q3r Q3U QgJ Qbg QbT.

Import Q3L Qoa Q5o Q4E QlL QbM QrB ProtectedGlobal Qa2 QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QpB QdT.
Import Q7w QYv Q5Q Q3b Q7h.
Import Q5p QVq Qe4 Q7U QMX QbL.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ Qkb.
Import Qae8 Qaox Q9G QSd QeH Qba QOe Qadx.
Import Qann QaOJ Qm8 Qb4.
Import QaPp Qwk QEd QET Qe3 Qb2 Qly.
Import QQ0 Qiu QaFB QaJL QaHX.
Import QaLK QaAj QQL QSN QaN6.
Import Qamq.
Import Qasj QpZ Qae9 QasB QQn Qan4 QarT.
Import QJe QaSE QaRg QaR1 QZ3.
Import Qcx QaEa QaQG.
Import QRh Qxb Qlz Qqh.
Import QNW.
Import QaJk QaRh.
Import QGl QaH Qay Qag QgF Qaw QcL Qct QbR QZ Qbk.
Import QalR Qo4 QZZ Q2j Qa5 Qah.
Import QL1 QYt QaZ QbB.
Import Qbu QaU QM7 QalD Qadi Qci Qao.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.

Import Qo4 Qxb.
Import QMI QVe Qdm QaaC.


Open Scope N_scope.

 
Theorem YcDJ input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ydd sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaW b /\lower<=clock b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl /\
w2n YF<=w2n cell /\w2n cell+8<=w2n bs /\YbO b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Ya5u start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YJp start en M Ren)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(YaH _ _ _ _ ToEn)as Ti.
destruct(YbUt input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaW b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaW b Yk3 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(YaH _ _ _ _ Rsys)as Tsb.
destruct(YaEI input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QbHj.

Module Q5Y.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QaB QaRW Qafj QgF Qah QbH Qau QKS QGI QaLR Qan Qaj QaN Qba QaD QaIO QQ Qab Qai QJ Qqh Qaa QG Qby Qad Qam.
Import QN.
Import Qo4 QJe.
Import QaTS Qb0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yawr {F}(start:state 64 F)lower:=forall b initial be,
reached QG.entry_call start YkD b ->reached QG.entry_call start(Seq YeU Ygg)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem YiB0 input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar en ->lower<=clock en ->
exists be bo key,(YaoV start lower ->Yawr start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YF<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached Yar en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(YJp start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(YaH _ _ _ _ ToEn)as Te.
destruct(Ydce input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(Yd3 _ _ _ _ _ Route)as ToInit;pose proof(YaH _ _ _ _ ToInit)as Ti.
destruct(Y2N start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tb.
destruct(Y3i input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed YoP=true ->reached YkD b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yam _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkD b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yam _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")YnH YkD=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached YkD b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")YnH YkD=true)R));exact BoB. }
assert(ToEnF:reached YkD b Yar en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).

destruct(YerG input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold Yo in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(YeV2 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(Ycdh start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm YoP=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydm YoP=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydm YoP=true)R)in N;exact(Jr log N).
Qed.

Theorem YfT5 input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaoV start lower ->Yawr start lower ->
reached QG.entry_call start Yar en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key /\w2n YF<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached Yar en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(YiB0 input ctxt s0 k lower en D U P At Cut)as(be & bo & key & W & H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Q5Y.
