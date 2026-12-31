From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0028 ProofBatch0002 ProofBatch0063 ProofBatch0024 ProofBatch0003 ProofBatch0074 ProofBatch0078 ProofBatch0079 ProofBatch0077 ProofBatch0087 ProofBatch0088 ProofBatch0076 ProofBatch0086 ProofBatch0025 ProofBatch0059 ProofBatch0046 ProofBatch0035 ProofBatch0021 ProofBatch0038 ProofBatch0080 ProofBatch0023 ProofBatch0018 ProofBatch0029 ProofBatch0039 ProofBatch0049 ProofBatch0036 ProofBatch0032 ProofBatch0037 ProofBatch0001 ProofBatch0116 ProofBatch0075 ProofBatch0072 ProofBatch0056 ProofBatch0064 ProofBatch0058 ProofBatch0071 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0081 ProofBatch0041 ProofBatch0004 ProofBatch0008 ProofBatch0010 ProofBatch0045 ProofBatch0005 ProofBatch0009 ProofBatch0026 ProofBatch0030 ProofBatch0061 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0019 ProofBatch0089 ProofBatch0083 ProofBatch0091 ProofBatch0090 ProofBatch0060 ProofBatch0084 ProofBatch0062 ProofBatch0082 ProofBatch0101 ProofBatch0085 ProofBatch0017 ProofBatch0092 ProofBatch0095.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations List.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcDZ.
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
Import alignment.
Import Qau Qat Qfw QaT Qa8 QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import QT Qit Qab Qat Qln QBR.
Import QHr SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QaT.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qg7 Qau Qat Qa8.
Import finite_map alist.
Import lemmas.
Import QlD Qa8 Qat QcDL Qb0o QHr Qau.
Open Scope N_scope.
  Lemma YhiE {F}(s:state 64 F)hp(X:word 64->N->Prop)key written second a b tab:Yd6 s hp(fun b0 n=>X b0 n \/(b0=key/\n=24))[auth_row written a;auth_row second b] ->(tab=written \/tab=second) ->forall row,YaD s hp row ->Yq row=tab ->forall p k,YV row p k ->YU key 24 p k.
Proof.
intros(Rows&_)Which row R Addr p k Seg.
destruct Which as[->| ->].
- destruct(Rows(auth_row written a)(or_introl eq_refl))as(Rm&Ap).
assert(Id:row=auth_row written a)by(rewrite<-(Yebw s hp row R),<-(Yebw s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
- destruct(Rows(auth_row second b)(or_intror(or_introl eq_refl)))as(Rm&Ap).
assert(Id:row=auth_row second b)by(rewrite<-(Yebw s hp row R),<-(Yebw s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcDZ.
Module QcDa.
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
Import alignment.
Import Qau Qbh Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QU QQ QN QT QJ QaP Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qit QQ Qac Qab QaK QN Qat Qae Qad Qbh Qbl Qa0 Qln QBR Qfr QeG QNh Qlt QRX Qg8.
Import QbJI Q7A QbJJ QHr QOE Qaq SiteTracker QUN Qyk QaU Qa2 QfC QbA Qb8n QG ProtectedGlobal QjA QlD QJ Qa8 Qau QbKt.
Import panLang.
Import QTe QcDZ QcDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertReadX.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=YlO written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  Theorem YhiF(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->alayout entry(fun b len=>b=key0/\len=24) ->scan entry ->alayout t(fun b len=>b=key0/\len=24) /\ scan t/\YiY t written second/\ (forall c,(w2n c+8<=w2n written \/w2n Yy<=w2n c) ->memory t c=memory entry c) /\ (forall h old fresh warm,Yn entry h ->List.Forall2(YaV entry bs)(block_rows++[YaJ])old ->List.Forall2(YaV entry tx)tx_rows fresh ->List.Forall2(YaV entry msg)message_access_rows warm ->Ydd entry h owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory entry a).
Proof.
intros M0 Base Global W S Dist Lex Here En E Flow Init InitCap Key0 Layout(Scan&Sep).
unfold alayout in Layout.
pose proof(path_mapped _ _ _ _ M0 Global)as M.
destruct(YfjX head u q args body ls rt written second M W S Lex Here En)as(-> &tab&key&Which&K&T&Arg&V).
assert(Ek:key=key0)by(unfold Ya in K,Key0;rewrite Key0 in K;injection K as E0;exact(eq_sym E0));subst key0.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mu.
destruct(YcO9 entry t o(proj1 Mu)E Flow)as[ret ->].
destruct Layout as(hp&a&b&X&H&Al&Cap&Pair&Bounds&Prefix&Cover&Directory&Index).
destruct(Yfkv start head u q args key M0 Base Global Lex Here K)as(pre&locals0&z&Visit&_&_&_&KeyHeap&Low&_&_&_&Query&ceiling&Ceil&High&Lim).
pose proof(Yfkw head pre initial key M Init InitCap Visit KeyHeap)as InitialFloor.
change(sourceBase<=w2n key)in Low;change(2701131776<=w2n key)in Low.
unfold Yn in H;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ceil;injection Ceil as<-.
pose proof(YhiE entry hp X key written second a b tab Pair Which)as Away.
destruct(YfjV entry t hp X(fun b len=>b=key/\len=24)written second a b tab key ret Pair ltac:(intros p0 k0[O|(-> & ->)];[exact(Bounds p0 k0 O)|split;[lia|split;[lia|exact High]]])Dist Which ltac:(lia)High Away Query H Al Cap Mu T Arg V E)as(top&a0&b0&Top&AlTop&Span&Next&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(NextScan:YxB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ YbI t msg/\ Yj5 t bs tx msg owns X/\ Y8p t top X).
{ refine(Yfoj entry t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top owns X Mu Directory Sep H Top AlTop Span Cover Index _ Dom Byte _).
+intros name I;exact(YbN name _(YbK name 8)_(proj1(forallb_forall _ _)setter_scan_names_checked name I)entry t _(proj1 Mu)E).
+intros base len c O C;exact(Kept base len c O C). }
split.
- exists top,a0,b0,X.
split;[exact Top|split;[exact AlTop|split;[exact(proj2 Span)|split;[exact Next|]]]].
split;[intros base len O;destruct(Bounds base len O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj(proj1(proj2(proj2 NextScan)))(conj(proj1 NextScan)(proj2(proj2(proj2 NextScan)))))).
- split.
+split;[eapply Yed;exact(proj1 NextScan)|exact(proj1(proj2 NextScan))].
+split;[|split].
*exists top,a0,b0;split;[exact Top|split;[exact AlTop|split;[lia|]]];split;[|exact(proj2 Next)].
intros row I;destruct(proj1 Next row I)as(Ready&Apart);split;[exact Ready|].
intros base len c k(-> & ->)Seg;exact(Apart _ _ _ _(or_introl Prefix)Seg).
*intros c[Before|Up].
-- destruct(N.le_gt_cases 88(w2n c))as[L|L].
++apply(Kept _ _ c Prefix);unfold YC;change(w2n Ync)with 88;lia.
++assert(Bad:~memaddrs entry c)by(change(~memaddrs u c);rewrite(proj2 Mu);intros Inside;pose proof(proj1(YCC c Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf1A entry t _ _ c(proj1 Mu)Bad(YaxM _ _ _ _ setter_decl)E).
-- destruct Which as[->| ->];[apply(Yfop entry t hp written a key ret(proj1(proj1 Pair _(or_introl eq_refl))))|apply(Yfop entry t hp second b key ret(proj1(proj1 Pair _(or_intror(or_introl eq_refl)))))];assumption.
*intros h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0.
destruct(Cover h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0)as(b1&len1&Xb&Cb).
exact(Kept b1 len1 a0' Xb Cb).
Qed.
End InsertReadX.
End QcDa.
Module Q7O.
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
Import QZ.
Import alignment.
Import Qau QbO Qa0 Qat Qfw Qae QaT Qa8 QU QY QQ QT QJ QZ QaP Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import QZ QT QU Qaa Qit QQ Qac Qab Qat Qae Qad QbC Qa0 Qln QBR Qfr Qg8.
Import Qaq SiteTracker QUN Qyk QaU QG ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import Qa0 QbC Qau QbO Qbs QcDa QT QJ QG QQ QaT Qae Qad Qab QU Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Qyk.
Import Parameters.
Import QcX Qa0 Qat Qa8 Qau QaT QbC QZ Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac QG Qg7 Qau Qat Qa8 QcB Qad QFk Q0i Qaa QaT.
Import extra.
Import ffi.
Import QY Qo3 QlD QaU Q6M QT Qad QQ QJ Qi7 QZ QU Qac Qhf QbY Qab Qau Qfw QbO Qa0 Qa8 QbC Qae Qaa Qat Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qa0 QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas.
Import SiteTracker.
Import QDM.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb15 Qb14 Q8c Qc7 Qiz Qawe.
Import Qb48 Q8b Qb4h Qb4i.
Import Qb4j Qln.
Import Qfr QdB Qa0.
Import Q0d.
Import Qj5 QfQ Qg8 Qbb Qgn.
Import QXJ.
Import QUi QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaP QbC QcX Qj9.
Import Qkf.
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QaZ Qac Qaa QG.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qaq Qad Qg7 QaT Qau Qat Qhx Qae Q6M QJ QaU QY QcDL QrE Qyk QWO Qcf QcDa Qa8 QbO Qb0o.
Open Scope N_scope.
  Lemma ready_frame {F}(s t:state 64 F)hp stop r:YaD s hp r ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YV r b n ->YC b n cell ->memory t cell=memory s cell) ->YaD t stop r.
Proof.
intros(Base&Width&Wide&C)Le Dm Bm Keep.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yf8 s t hp stop _ _ _(table_lanes r)_ C Le Width eq_refl Dm Bm Keep).
Qed.
  Definition Yc7 {F}(u:state 64 F)(tx:word 64):=exists hp,Yn u hp/\ forall off,(off=16 \/off=48) ->exists row,Yl u tx off=Word(Yq row) /\YaD u hp row.
Lemma YhiG off:(off=16 \/off=48) ->exists spec,List.In spec tx_rows/\record_offset spec=off.
Proof.
intros[->| ->].
- exists Ywz;split;[unfold Ywz,tx_rows;cbn[List.In];tauto|reflexivity].
- exists(Build_record_table 48 32 32 8);split;[unfold tx_rows;cbn[List.In];tauto|reflexivity].
Qed.
  Theorem YhiH {F}(head u t:state 64 F)ls(written second:word 64) (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)(owns:word 64->N->Prop) (start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->YlO written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns(set_locals ls(dec_clock u))(fun b len=>b=key0/\len=24) -> (registered_scan_tables(set_locals ls(dec_clock u))bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI(set_locals ls(dec_clock u))msg) ->Yc7(set_locals ls(dec_clock u))tx ->Yc7 t tx.
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc(hq&Hq&Rd).
destruct(YhiF head u t ls written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc)as(_& (Sct&_) &_&Kept&Read).
set(entry:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcO9 _ t o(proj1 Me)E Fin)as[ret ->].
pose proof(proj1(proj1 Sc))as(h1&os&fs&ws&Ptr&Al1&Cap1&BsTx1&TxF1&_&_&_&_&_&Bl&Tl&Wl&G&_&_).
pose proof(YmI _ hq h1 Hq Ptr)as Eq1;subst hq.
destruct(YpX _ t h1 ret Me Ptr Al1 Cap1 E)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(YhiG off Hoff)as(spec&Tin&Eoff).
destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Ybq entry tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
rewrite Eoff in SlotI.
assert(Ai:Yq row=Yq item)by(rewrite Slot in SlotI;injection SlotI as E0;exact E0).
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq;apply in_elt).
pose proof(proj1(proj1 G item It))as Ri.
pose proof(Yebx entry h1 h1 row item Ready Ri Ai)as Er;subst row.
exists item;split.
- unfold Yl in*;rewrite(Read h1 os fs ws Ptr Bl Tl Wl G);[exact Slot|].
right;left;unfold YC;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(Ycla t h1 top item);[|lia].
apply(ready_frame entry t h1 h1 item Ready(N.le_refl _)Dm Bm).
intros b0 n0 cR Seg C;apply(Read h1 os fs ws Ptr Bl Tl Wl G).
right;right;right;exists item,b0,n0;exact(conj It(conj Seg C)).
Qed.
End Q7O.
Module QcDb.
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
Import QZ.
Import alignment.
Import Qau QbO Qat Qfw Qae QaT Qa8 QT QJ QZ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa Qit Qab Qat Qae Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import Qau QbO Qbs QcDa QT QJ QaT Qae Qab Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qat Qa8 Qau QaT QZ Qaa.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qg7 Qau Qat Qa8 QcB Qaa QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QJ Qi7 QZ Qhf QbY Qab Qau Qfw QbO Qa8 Qae Qaa Qat Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaP.
Import QT QZ Qao Qa3 Qoa Qa6 QaZ Qaa.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qg7 QaT Qau Qat Qhx Qae Q6M QJ QcDL QcDa Qa8 Q7O QbO.
Open Scope N_scope.
  Lemma YGw {F}(s t:state 64 F)tx hp top:Yc7 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<=w2n hp ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yc7 t tx.
Proof.
intros(hq&Hq&Rd)H Ht Le Dm Bm TxH Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq;injection Eq as<-.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot|].
destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt hq);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b n cR Seg C;destruct(Ydo s hq row b n Ready Seg)as(_&Hi).
apply Keep;unfold YC in C;lia.
Qed.
End QcDb.
Module QcDc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH QZ QJ QT Qfv QbL Qae QaX QHq QlD Qas Qbs QaT.
Import panSem.
Import Qa0 QaT QbC Qau QbO Qbs Qae QZ Qab.
Import finite_map alist.
Import QT QJ QaH.
Import asm.
Import QhQ QaM QaX QZ Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import QIy QZ Q7O QbO.
Open Scope N_scope.
    Lemma YhiI {F}(s:state 64 F)bs tx fence hp:Yeia s bs tx fence ->Yn s hp ->w2n fence<=w2n hp ->Yc7 s tx.
Proof.
intros(old&fresh&Bl&Tl&Rd)H Le.
exists hp;split;[exact H|].
intros off Hoff.
destruct(YhiG off Hoff)as(spec&Tin&Eoff).
destruct(Ybq s tx tx_rows fresh spec Tl Tin)as(pre&item&post&Eq& ((_&Slot) &_)).
rewrite Eoff in Slot.
exists item;split;[change(Yl s tx off=Word(Yq item))in Slot;exact Slot|].
apply(Ycla s fence hp item);[|exact Le].
apply Rd;apply in_or_app;right;rewrite Eq;apply in_elt.
Qed.
End QcDc.
Module QcDd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ Qau QbO Qa8 Qat QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw QbO Qa0 QdQ Qa8 Qbh QaC QaK Qae Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY QbO QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QQ Qbh.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qat QaK Qbs QaC Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD QbKx QeG Qas QbO Qa0 Qbh QaT Qbl Qb2.
Import Qg8 QdB Qau Qa8 Qat Qae QJ Qad Qab QQ QT QaP.
Import QaK QaC Qln.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC Qbl Qbh QaK QeG QWO QT QJ QQ Qae Qad Qab Qh7 Qhx QaX Qa0 Qat Qa8 QaT Qau QbMv QTe QdQ QbO.
Open Scope N_scope.
  Theorem YhiJ {F}{extra:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->YbI s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t extra/\ YbI t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YmI s h hp H0 H)as E;subst h.
destruct(YfuU s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yyc s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydo s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YC in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcDd.
Module QcDe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ Qau Qa8 QlD QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qau Qi7.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw QdQ Qa8 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import Qbs Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD QbKx Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw QT Qit Qab.
Import Qln QBR.
Import QdB QaT QaP.
Import SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d QdQ Qau.
Open Scope N_scope.
  Lemma YhiK {F}{E:word 64->N->Prop}(s t z:state 64 F)(hp stop:word 64)(X:word 64->N->Prop)pair moved(lo written:word 64):Yd6 s hp(fun b len=>X b len \/E b len)pair ->Yd6 t stop(YtM lo written)pair -> (forall row,List.In row pair ->Yav(YV row)moved) ->memory z=memory t ->memaddrs z=memaddrs t ->be z=be t ->Yd6 z stop(fun b len=>(X b len \/YV moved b len) \/E b len)pair.
Proof.
intros Pre Post PA Mz Dz Bz.
pose proof(Yyc t z stop stop _ pair Post(N.le_refl _)Dz Bz(fun r b n a _ _ _=>f_equal(fun m=>m a)Mz))as G.
split;[|exact(proj2 G)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b n c k[[Xb|Mb]|Eb]Sg.
- exact(proj2(proj1 Pre r I)b n c k(or_introl Xb)Sg).
- exact(YCN r moved(PA r I)b n c k Mb Sg).
- exact(proj2(proj1 Pre r I)b n c k(or_intror Eb)Sg).
Qed.
End QcDe.
Module QcDf.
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
Import QZ.
Import alignment.
Import QcA Qcy Qau QbO Qat Qfw Qae QaT Qa8 QT QJ QZ QaP QaQ Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa Qit Qab Qat Qae QbC QaQ Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import QbC Qau QbO Qbs QcDa QT QJ QaT Qae Qab Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qat Qa8 Qau QaT QbC QZ Qaa.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qg7 Qau Qat Qa8 QcB Qaa Qcy QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QJ Qi7 QZ Qhf QbY Qab Qau Qfw QbO Qa8 QbC Qae Qaa Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qao Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL QcDa QaQ Qab QT QJ QqP Qeg Qas Qhx Qat Qau Qcy Qae QZ Qa8 Qaa QaT QbC QaP QcA Q7O QbO.
Open Scope N_scope.
  Theorem YhiL {F}(s t:state 64 F)bs tx msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yc7 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yc7 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own(hq&Hq&Rd)H Ht Le TxEnd Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(YhiG off Hoff)as(spec&Member&Eoff).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya9 s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot| |];destruct Hoff as[-> | ->];rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydo s hq row b len Ready Seg)as(L&Hi).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
unfold YC in C.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
End QcDf.
Module QcDg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qae QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qi7.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qae Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 Qae QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw QT Qit Qab.
Import Qln QBR.
Import QdB QaT Qae QaP.
Import SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d.
Import Qau QTe.
Open Scope N_scope.
  Lemma YhiM {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
End QcDg.
Module QcDh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qae QZ QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qi7 QZ.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QZ Qhf QbY Qab Qau Qfw Qa8 Qbh QaC Qae Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qbh.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs QaC QZ Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas Qbh QaT.
Import QdB Qau Qa8 Qae QJ QZ Qab QT QaP.
Import QaC Qln.
Import pan_commonProps.
Import Qas Qfw QT Qit Qab.
Import Qln QBR.
Import QdB QaT Qbh Qae QaP QZ.
Import SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d.
Import Qau QaC QTe.
Open Scope N_scope.
  Lemma YhiN {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma YhiO {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma YhiP {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->exists w1,List.In w1 wl/\Yl s msg 152=Word(Yq w1).
Proof.
intros W;unfold QaC.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
Qed.
End QcDh.
Module QcDi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qae QOE QZ QQ QJ QcN Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcN Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 Qa8 QbC QcN Qae Qaa Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat Qa0 QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qdj Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae Qv8.
Import Qat Qbs QbC QZ Qaa QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qdj QbKw Qas Qaa Qa0 QbC QaT.
Import Qg8 QdB Qau Qa8 Qat Qae QJ QZ Qab QQ QT QU QaP.
Import QcN Qln QbL5 Qcy.
Import pan_commonProps.
Import Qas Qfw QT Qit QQ Qab.
Import Qln QBR.
Import QdB QaT Qa0 QbC Qae QaP Qat QZ QU Qaa Qg8.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d Qcy.
Import Qau QbLG QbKw QbL5 QTe QcN QbLL QbMt QcDh Qww Qaz3 Qdj.
Open Scope N_scope.
  Theorem YhiQ {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yau r<=24 ->aligned 3 key ->Yav(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->storage_before s tx fence ->storage_before t tx fence.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(YhiN s h1 hp Ptr H)as E1;subst h1.
pose proof(YhiN s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)r).
{ pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(YfuO s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YhiN s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(YfpN s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(Yfov s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(YfpA s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(YhiO t z stop Gzt Hs)as Hz.
pose proof(Yij t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(YhiP s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(tab&TsN& (DomS&Field) &Root&Below&End).
assert(InPeer:List.In(Build_record_table 32 20 24 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fs _ Tl InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
change(Yl s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
pose proof(Qaz3.YeWn(os++fs)wl q r ND IqCold Iw)as Ne.
pose proof(proj2 G r q Iw' IqFull(not_eq_sym Ne))as Apq.
exists(Yq q);split;[rewrite(Gk _(or_intror(or_introl eq_refl)));exact TsN|].
split;[split;[rewrite Dts;exact DomS|]|split;[|exact(conj Below End)]].
- unfold Yl in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Field|].
unfold YC;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- unfold Yep,Yl in*.
rewrite(Keep(Yq q)88(Yq q+n2w 56)%w);[exact Root|lia|lia|lia| |].
+intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
+unfold YC;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End QcDi.
Module QcDj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qae QOE QZ QQ QJ QcN Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcN Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 QbC QcN Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qat Qbs Qbi QbC QZ Qaa QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD QbKw Qas Qaa QbC QaT.
Import Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qab QQ QT QU QaP.
Import QcA QcN Qln QbL5 Qcy.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QdB.
Import QOE SiteTracker.
Import Q0d.
Import QbLG QbKw QbL5 QbMt QcDh Qaz3.
Import Qbs.
Import QaX.
Import QcB.
Import Qo3.
Import Qj5 Qg8 Qbb Qgn.
Import QXJ.
Import QbLL QcA Qcy QHr QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaP QbC.
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QaZ Qaa.
Import Qbi ProtectedGlobal QcN.
Import Qab QLu QaM QIL Qg7 QaT Qau Qat Qhx Qae Q6M QJ QcDL QcDa Qa8 Q7O.
Open Scope N_scope.
  Theorem YhiR {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yau r<=24 ->aligned 3 key ->Yav(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yc7 s tx ->Yc7 t tx.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(YhiN s h1 hp Ptr H)as E1;subst h1.
pose proof(YhiN s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)r).
{ pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(YfuO s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YhiN s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(YfpN s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(Yfov s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(YfpA s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(YhiO t z stop Gzt Hs)as Hz.
pose proof(Yij t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(YhiP s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(hq&Hq&Rd).
pose proof(YhiN s hq hp Hq H)as Eq0;subst hq.
exists stop;split;[exact Hs|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot0&RdyR).
destruct(YhiG off Hoff)as(spec&Member&Eoff).
destruct(Ybq s tx _ fs _ Tl Member)as(xs&q&ys&EqF& (_&Sl) &_).
rewrite Eoff in Sl.
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite EqF;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
assert(Same:q=row).
{ apply(Ya9 s hp hp q row(proj1(proj1 G q IqFull))(YaQ s hp row RdyR)).
change(Yl s tx off=Word(Yq q))in Sl;congruence. }
subst q.
pose proof(Qaz3.YeWn(os++fs)wl row r ND IqCold Iw)as Ne.
pose proof(proj2 G r row Iw' IqFull(not_eq_sym Ne))as Apq.
destruct(proj1(proj1 G row IqFull))as(Bq&Wq&Wide&Rep).
exists row;split.
- unfold Yl in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Slot0|].
unfold YC;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hp stop row RdyR Bl1 Dts Bts).
intros b len cR Seg C.
destruct(YcI s hp _ _ _ _ Rep Bq Wide b len Seg)as(L88&L24&Lhp).
apply(Keep b len cR L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k Seg Sg).
Qed.
End QcDj.
Module QcDk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qae QOE QZ QQ QJ QcN Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcN Qau Qat Qi7 QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN Qbh QaC Qae Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ Qbh.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qat Qbs Qbi QaC QZ QcN Qao.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD QbKw Qas Qbh QaT Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qab QQ QT QU QaP.
Import QaC QcA QcN Qlt Qln QbL5 Qcy Qr7.
Import pan_commonProps.
Import Qas Qfw Qb2 QT Qit QQ Qab.
Import Qln QBR.
Import Qfr QdB QaT Qbh Qae QaP Qat QZ QU Qg8.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d Qcy Qbi QUi.
Import Qau QbLG QbKw QbL5 QaC QTe QcN Qlt Qr7 QcA QbLL QbMt QbLH QcDe.
Open Scope N_scope.
  Lemma YvY {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma YhiS {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma YhiT {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->exists w1,List.In w1 wl/\Yl s msg 152=Word(Yq w1).
Proof.
intros W;unfold QaC.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
Qed.
Theorem YhiU {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yau r<=24 ->aligned 3 key ->Yav(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ YiY t written second/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ w2n fence<=w2n msg/\w2n msg+176<=w2n first.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&_&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(YvY s h1 hp Ptr H)as E1;subst h1.
pose proof(YvY s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)r).
{ pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(YfuO s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YvY s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(YfpN s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(Yfov s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(YfpA s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(YhiS t z stop Gzt Hs)as Hz.
pose proof(Yij t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(YhiT s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
assert(Lz:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z Ex).
{ exists stop,a0,b0,(fun b len=>X b len \/YV moved b len).
split;[exact Hz|split;[exact Als|split;[exact Bl2|split]]].
{ exact(YhiK s t z hp stop X[auth_row written a0;auth_row second b0]moved Ync written Group Gt PAm Mzt(eq_sym Dtz)(eq_sym Btz)). }
split;[|split;[left;exact Pre|split;[|split]]].
- intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct(proj1 Trz)as(Bm&Wm&Sm&Rpm);exact(YcI z stop _ _ _ _ Rpm Bm Sm base len Mb).
- exact(YfpP s z bs tx msg fence first owns X hp os fs wl r moved stop H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fz Iw' Hz(proj1 Trz)Am(fun base bytes cell P1 P2 P3 P4 P5=>eq_trans(f_equal(fun m=>m cell)Mzt)(Keep base bytes cell P1 P2 P3 P4 P5))).
- exact(YfpO z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCz(fun b len P=>or_introl P)).
- assert(Gz:FLOOKUP(globals z)(Yag false)=FLOOKUP(globals s)(Yag false)).
{ rewrite Gzt;exact(Gk _(or_intror(or_intror(or_introl eq_refl)))). }
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Ri).
destruct(YcI s hp _ _ _ _ Ri Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)r).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yq index)88(or_introl(conj eq_refl eq_refl)))wl r c k Wl Iw(proj1 Tr)Sg). }
assert(Hd:YRf s z(Yq index)).
{ intros c C;rewrite Mzt;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx C). }
exact(YfpQ s z hp stop index moved X H Name Ready IxCov Gz Hd Hz). }
split.
- refine(YRl written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z t stop stop _ Lz Ixz Mz Hz Hs Als(conj(N.le_refl _)Bl2)_ Dtz Btz _).
+intros k _;rewrite<-Gzt;reflexivity.
+intros c _;exact(f_equal(fun m=>m c)(eq_sym Mzt)).
- split;[exact(Yzg z t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Mz(eq_sym Mzt)(eq_sym Gzt)Dtz Btz Fo(conj(Yed z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCz)Ixz))|].
split;[exists stop,a0,b0;exact(conj Hs(conj Als(conj Bl2 Gt)))|].
split;[intros b1 len c O C;rewrite<-Mzt;exact(Fz b1 len c O C)|exact(conj L3 L4)].
Qed.
End QcDk.
Module QcDl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qae Qaa Qad QaM Qab Qaj QJ QQ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QPL QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import Qaj Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qb0 Qa8 Qao Qbu.
Import panSem.
Import QHr Qau Qa8 QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 Qbu Qae Qaa Qao Qb0.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qb0 Qbu Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qau Qa8 Qae QJ Qad Qab QQ QT QaP.
Import QaQ Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import QPL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B QVG Qh7 Qhx.
Import QaT.
Import QbMw QTe QxB QnJ Q8c QHr QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Qdu QpM Qaj QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d Qau QaT Qa8 QbMw Qb0 Qbu Qlt Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ QF5 QxB QaMl QPL QQ Qdu QaQ Qj5 Qfr Qg8 Qad Qae Qaa QWM QcF Qb0j Qhx QJ QaP Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QbN2 QcDd Qww Q7O QcDb QcDk.
Open Scope N_scope.
  Theorem YhiV {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n a<w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAq _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYD _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq s t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YGw s t tx hp top RdS H Ht Sp1 Dm Bm);[lia|intros a Ha;apply Keep;lia]]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvY _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
Theorem YhiW {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Eq Dm Bm watch J(Js&KRw).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
apply(YhiV head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Me Pre Ord);[|intros key _;now rewrite Gl|exact Dm|exact Bm|intros j _;now rewrite Mem|exact KRw|exact Js].
intros hp H;pose proof Js as((_&_&Tb&_) &_);pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YvY _ hq hp Hq H)as E;subst hq.
exists hp;split;[unfold Yn;now rewrite Gl|split;[exact Al|split;[lia|split;[exact Cap|intros a _;now rewrite Mem]]]].
Qed.
End QcDl.
Module QcDm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 Qas Qat QfG Qbs Qae Qaa Qad QaM QY Qab QJ QG QQ QN QT Qac QaH Qfv Qah ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD Qbn QHr QF5 QbA QTe.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Import Parameters.
Import Qa7 QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac Qhf Qan Qeq QbY Qab Qau Qfw QbO.
Import Qbs Qaa Qb0 Qa8 Qcw Qaq Qat Qao Qbu.
Import panSem.
Import QHr Qau QbO Qa8 Qat QlD Qad Qae QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qau Qi7 Qbu Qae Qaa Qat Qao Qb0.
Import asm.
Import Qko QkC QaS.
Import list.
Import alist.
Import Base.
Import QT QN QbA QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qbn Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qan Qah Qa7 Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu Qaw QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf Qeq QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg QbA.
Import Classical.
Import QJ Qaq Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qb0 Qbu Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ Qa7 QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qat Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QbO Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat Qae QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ Qcw Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import QbJH Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF Qb0j Qb3e QaM QbEw.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QbMw QTe QxB QnJ Q8c Qaw QHr QlD QbO Qau Qat Qa8 QbJ9 Qab QF5 QbJG QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae Qaa Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QaS Q7G QG Qan Qah Qdu QpM QaU Qbn QbK6 QbJn QDT QbA.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QaS Qa7 QTe QHr QxB Qaw Qc7 Qas Qke QdL Qqo Qa6 Qmk.
Import Qj4 Q5B Qao.
Import QrD QeL SiteTracker.
Import QpM QcF Q0d QaQ QaT Qeq QbN2 QbN0 QbK6 QbJG QVs Qcf Qb0 Qbu Qlt Qau QbO Qa8 QbMw QN QT QJ QQ Qac QY Qab Qbn QaU Qb0j QaP Qaq Qad Qae QlD Q8c Qaa QaM Qah QfR QG QkC Qcw Qat Qbj6 QbEw Q7G QbJH QcDd Qww Q7O QcDf QcDk.
Open Scope N_scope.
  Theorem YhiX {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64)(rv:panSem.v 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yk9(set_locals ls(dec_clock x)) ->reached YeH st Yk9(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->o=Some(panSem.Return rv) ->rv<>ValWord(n2w 0) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first owns ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->exists key,Yn(set_locals ls(dec_clock x))key/\rv=ValWord key/\ J t/\Y7 t bs tx msg fence first(YkK owns key) /\(forall a,YcM key 20 a ->YC key 24 a).
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Ret Nz RTo Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQU _ _ _ _ Re)(Yac _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydo _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(YfjP _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1w o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfue _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Al8:YaK(w2n a+8)(globals(set_locals ls(dec_clock x))))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoW:w2n wsF+640<=w2n a)by lia.
assert(Fl:YaZ o)by(destruct o;[exact Fin|exact I]).
exact(Yfub start _ a wsF M(Yac _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhE Yk9 _ _(proj1 Me)(YfmN input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
subst o.
destruct(YfWH _ t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YvY _ top(Yab hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfWC start _ t rv M(Yac _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
exists hp;split;[exact H|split;[exact Erv|]].
assert(KR:Y7 t bs tx msg fence first(YkK owns hp))by exact(Ygpl _ t bs tx msg fence first hp _ owns RTo Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
refine(conj _(conj KR Words)).
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YhiL _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvY _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcDm.
Module QcDn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ QcN QaU Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QcN Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN QaK Qae Qaa Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qat QaK Qbs QZ Qaa QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaK QcN Qln QbL5 Qcy.
Import pan_commonProps.
Import Qas Qfw Qit Qab.
Import Qln QBR.
Import Qfr QdB QaT Qae QaP Qat Qad Qg8.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ Qa8.
Import Q0d Qcy.
Import Qau QaK QTe QcN.
Import QT QU QQ QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR QbMx QbL5 Q5B Qao Qaa QbLL QbMt QaU.
Import Parameters.
Import Qww QcDi Q7O QcDj QcDk.
Open Scope N_scope.
  Theorem YhiY {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)r(key:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yau r<=24 ->aligned 3 key ->Yav(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yl s msg 152=Word(Yq r) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t.
Proof.
intros M Fr Ev Slot Ha TrK Bytes Aa Ap Run Fin S152 Bo To Fo watch J((Lay& (_&Ix) &_&Wt) &PL&StS&RdS).
destruct(YfuW s t o(proj1 M)Run Fin)as(ret& ->).
pose proof Lay as Lay0;pose proof Lay as Lay1.
destruct(YhiU s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo)as(Lt&Sct&Tbt&OwnF&Lm1&Lm2).
destruct Lay0 as(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
destruct(TrK hp H)as(Tr&Ka).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)r).
{ pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay1 hp a0 b0 H GroupB)as RTo.
destruct(YfuO s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YvY s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
assert(KF:forall hp' r',Yn s hp' ->Yl s msg 152=Word(Yq r') ->Ybi s hp' r' ->w2n key+24<=w2n hp' /\Yav(fun c k=>c=key/\k=24)r' /\Yd6 s hp'(YtM Ync written)[auth_row written a0;auth_row second b0] /\ (forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)r')).
{ intros hp' r' H' S' R'.
pose proof(YvY s hp' hp H' H)as E3;subst hp'.
assert(Ar:Yq r'=Yq r)by(rewrite S152 in S';injection S' as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s hp hp r' r R'(proj1 Tr)Ar)as Er;subst r'.
exact(conj Ka(conj Ap(conj GroupB PA0))). }
destruct(YfpB s t bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child key written second a0 b0 ret M Fr Ev PL(ex_intro _ _ Slot)Ha Aa KF Run)as(_&_&_&_&_&_&_&_&_&_&_&PLt).
destruct(YfpA s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(Hi&_).
split;[|exact(conj PLt(conj(YhiQ s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo StS)(YhiR s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo RdS)))].
split;[exact Lt|split;[exact Sct|split;[exact Tbt|]]].
intros a W;rewrite<-(Wt a W).
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(HL:w2n Yy=2952790016)by(vm_compute;reflexivity).
pose proof(w2n_lt first)as FL.
unfold YH,scratchStart,scratchEnd in Fr;destruct Fr as(F1&F2&_).
destruct W as[->|[->|[->|[->| ->]]]].
1-3:apply Hi;rewrite HL,Yo by lia;lia.
1-2:apply(OwnF fence(w2n first-w2n fence)_ Fo);unfold YC;rewrite Yo by lia;lia.
Qed.
End QcDn.
Module QcDo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 Qau Qa8 QlD QU QaD Qae QZ QQ QJ QcN QaU Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcN Qau QqD QaD Qi7 QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU Qhf QaD QbY Qab Qau Qfw Qa8 QcN Qae Qao QP1.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QQ QaD.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs QZ QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B QP1 Qas QaT.
Import Qfr Qg8 QdB Qau Qa8 Qae QJ QZ Qab QQ QT QU QaP.
Import QcN Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qab.
Import Qln QBR.
Import Qfr QdB QaT Qae QaP Qg8.
Import QHr SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import Qau QTe QcN.
Import QT QU QQ QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Q5B QaU Qa8 Qao QbMy QbMx Qww Q7O QcDn.
Open Scope N_scope.
  Lemma YhiZ {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydv s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
Theorem Yhia {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yl s msg 152=Word(Yq r) ->(forall hp,Yn s hp ->YaR s hp r) ->aligned 3 key/\Yav(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t.
Proof.
intros M Fr Ev KeyP Run0 Fin Bo To Fo watch J J0.
destruct(YfuW s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(YfuZ s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run(proj1(proj2 J0)))as(r&S152&Slot&Bytes&TrR).
destruct(YhiZ s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
exact(YhiY head s t child r key o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Fr Ev Slot Ha(fun hp H=>conj(TrR hp H)(Ka hp H))Bytes Aa Ap Run0 Fin S152 Bo To Fo J0).
Qed.
End QcDo.
Module QcDp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 Qau Qa8 QlD QU Qad Qae QZ QQ QJ QcN QaU Q6M QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcN Qau QqD Qi7 QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN Qae Qao Qcy QP1.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs QZ QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B QP1 Qas QaT.
Import Qfr Qg8 QdB Qau Qa8 Qae QJ QZ Qad Qab QQ QG QN QT QU QaP.
Import QcN Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qit Qab.
Import Qln QBR.
Import Qfr QdB QaT Qae QaP Qad Qg8.
Import Q7A QHr SiteTracker QG ProtectedGlobal QlD QJ.
Import Q0d Qcy QUi.
Import Qau QTe QcN.
Import QT QN QU QQ QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Q5B QaU Qa8 Qao QbMy.
Import QrD QeL SiteTracker.
Import QpM QlD QcF QqD QaM.
Import ProtectedGlobal QG Qad QU Qab QQ.
Import QN QT Qae QJ QbMy Q7G QP1 Q0d QUi Qcf Q7A Qww Q7O QcDo QcDk.
Open Scope N_scope.
  Lemma Yhib {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yvb s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yl s msg 152=Word(Yq r) /\forall hp,Yn s hp ->YaR s hp r.
Proof.
intros(RM&_&W152&_).
destruct W152 as(h1&r&G152&Tr1).
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(YfuX s msg warm Wl)as(w1&Iw&Ew1&_).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yq w1=Yq r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya9 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|].
intros hp H;pose proof(YvY s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
Theorem Yhic {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaR s hp r0 ->Yl s msg 152=Word(Yq r0) ->YRf s z(Yq r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->J t'.
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Yk9)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfWH(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(Ydv _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhib s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yab hp(n2w 24)))by exact Hz.
refine(Yhia head _ t' child o' written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Fr Evu _ Run Fin Bo To Fo Jw).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yl(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yl s msg 152).
{ unfold Yl;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yq r=Yq r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YRf s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yq r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YG7 s _ hp(Yab hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(YecM s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YvY _ hp'(Yab hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcDp.
Module QcDq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 Qau Qa8 QlD QU Qad Qae QZ QQ QJ QcN QaU Q6M QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcN Qau QqD Qi7 QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN Qae Qao QP1.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs QZ QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B QP1 Qas QaT.
Import Qfr Qg8 QdB Qau Qa8 Qae QJ QZ Qad Qab QQ QG QN QT QU QaP.
Import QaQ QcN Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qab.
Import Qln QBR.
Import Qfr QdB QaT Qae QaP Qad QVG Qg8.
Import Q7A QHr QbJH SiteTracker QG ProtectedGlobal QlD QJ.
Import Q0d QUi.
Import Qau QaQ QTe QcN.
Import QT QN QU QQ QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Q5B QaU Qa8 Qao.
Import QrD QeL SiteTracker.
Import QpM QcF QqD QaM.
Import ProtectedGlobal Qab.
Import QN QP1 Q0d QUi Qcf Q7A QaT QlD Qau Qa8 Qae Qad Q7G QT QU QJ QQ QG QcD3 QbJH QVG Qww Q7O QcDp QcDk.
Open Scope N_scope.
  Theorem Yhid {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaR s hp r0 ->Yl s msg 152=Word(Yq r0) ->YRf s z(Yq r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->forall key,rv=ValWord key ->Y7 z bs tx msg fence first(YkK owns key) ->Y7 t' bs tx msg fence first(YkK owns key).
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw key0 Ek0 RTz.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Yk9)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfWH(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
rewrite Erv in Ek0;injection Ek0 as<-.
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(Ydv _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhib s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yab hp(n2w 24)))by exact Hz.
assert(RTw:Y7(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))bs tx msg fence first(YkK owns hp)).
{ pose proof RTz as(hz&_&_&_&Hz0&Az&Lz&_).
destruct(YAq z bs tx msg fence first hz _ RTz Hz0)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))hz Hz0 Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
refine(YhhX _ t' child o' bs tx msg fence first(YkK owns hp)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Evu _ Run Fin(proj1(proj2 Jw))RTw(or_introl Bo)(or_introl To)(or_introl Fo)).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yl(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yl s msg 152).
{ unfold Yl;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yq r=Yq r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YRf s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yq r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YG7 s _ hp(Yab hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(YecM s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YvY _ hp'(Yab hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcDq.
Module QcDr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 Qas Qat QfG Qbs QaM QY Qab QJ QG QQ QT Qac QaH Qfv Qah ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qa7 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac Qhf Qan Qeq QbY Qab Qau Qfw.
Import Qbs Qa8 Qcw Qaq Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QQ QJ QaU Q6M QT.
Import extra.
Import QT QQ Qab QJ Qau Qi7 Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qan Qah Qa7 Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf Qeq QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ Qa7 QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ QY Qab QQ QG QT QaP.
Import QaQ Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q7A QbJH Q0d.
Import QWM Qfr Qj5 QcF Qb0j Qb3e Qkf QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c Qaw QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg.
Import QT QJ Qaq QY Qac SiteTracker Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Q7G QG Qan Qah Qdu QpM QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M.
Import Qa7 QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 Q5B.
Import QrD QeL SiteTracker.
Import QpM Q0d QaT Qeq Qcf Qau Qa8 QlD Q8c QaM QfR Qcw Q7G QbJH Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ Qaw QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qac Qah QWM Qb0j Qhx QaU QJ Qaq QaP QT Qab.
Import ProtectedGlobal.
Import Qao QG QkC QcF QY QbN4 Q7A Qww Q7O QcDl QcDm QcDq QcDp.
Open Scope N_scope.
  Theorem Yhie {ExtraR:word 64->N->Prop} input ctxt s0 k(head sc z t:state 64 HostMemory.HostMemory)(child:word 64)(rv:panSem.v 64)b ls rt o body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmJ sc ->reached YeH st YmJ sc ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF)) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->QJ.entry_call sc(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals sc)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals sc)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))=(o,t) ->Yah o ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J sc ->exists key,rv=ValWord key/\J t/\Y7 t bs tx msg fence first(YkK owns key) /\ (forall a,YcM key 20 a ->YC key 24 a).
Proof.
intros D start Rs Rst Room Sp Keys Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Er Nz Evu En Run Fin watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
assert(Here:YN YmJ(strlit "recover_authority")[Yts])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
pose proof(YbD _ sc _ sc _ _ body1 ls1 rt1(reached_root _ _)Here Enr)as Inside.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enr)as Id;change(body1=Yk9)in Id;subst body1.
pose proof(@YhiW _ ExtraR head sc(set_locals ls1(dec_clock sc))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord eq_refl eq_refl eq_refl)as Tr1.
pose proof Js as Js0;pose proof(proj1(proj1(proj2(proj1 Js0))))as Sc0.
assert(J1:J(set_locals ls1(dec_clock sc))).
{ refine(proj1(Tr1(conj Js _)));refine(Yd3 sc bs tx msg fence first owns _ _(proj1 Sc0));intros b0 len[O|[]];exact O. }
pose proof(proj1(proj1(proj2(proj1 J1))))as Sc1.
destruct(YhiX input ctxt s0 k head sc z child[Yts]Yk9 ls1 rt1(Some(panSem.Return rv))written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF rv D(reached_trans _ _ _ _ _ _ Rs Inside)(reached_trans _ _ _ _ _ _ Rst Inside)Room Sp Keys Enr Er I eq_refl Nz(proj1 Sc1)Fr Own Pre BsA ArrF BsW Ord J1)as(key&Hk&Erv&Jz&KRz&Words).
pose proof(YI _ _ _ _ Er Ms)as Mz.
assert(Jw:J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))).
{ refine(proj1(@YhiW _ ExtraR head z(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mz Pre Ord eq_refl eq_refl eq_refl(conj Jz _))).
refine(Yd3 z bs tx msg fence first owns _ _(proj1(proj1(proj1(proj2(proj1 Jz))))));intros b0 len[O|[]];exact O. }
pose proof(Yfuj start st sc z bsF wsF Yk9 ls1 rt1 rv bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child M(Yac _ _ _ D)Room Sp Keys Rst Rs(proj1(proj2 Js))Enr Er)as HdrKeep.
exists key;split;[exact Erv|split;[|split;[|exact Words]]].
- exact(Yhic head sc z t child rv b ls rt o Yk9 ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw).
- exact(Yhid head sc z t child rv b ls rt o Yk9 ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw key Erv KRz).
Qed.
End QcDr.
Module QcDs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QbKQ Qj5 Qas QfG Qbs Qaa QaM QY Qab QJ QG QQ QN QT Qac QaH Qfv Qah ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD Qbn QHr QF5 QbA QTe.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Import Parameters.
Import Qa7 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac Qhf Qan Qeq QbY Qab Qau Qfw QbO.
Import Qbs Qaa Qb0 Qa8 Qaq Qao Qbu.
Import panSem.
Import QHr Qau QbO Qa8 QlD QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau Qi7 Qbu Qaa Qao Qb0.
Import asm.
Import Qko QkC QaS.
Import list.
Import alist.
Import Base.
Import QT QN QbA QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Qbn Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qan Qah Qa7 Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf Qeq QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg QbA.
Import Classical.
Import QJ Qaq QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qb0 Qbu Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab Qa7 QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QbO Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 QJ QY Qab QQ QG QN QT QaP.
Import Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb Q5B Qh7 Qhx.
Import QaT.
Import QbMw QTe QxB QnJ Q8c Qaw QHr QlD QbO Qau Qa8 QbJ9 Qab QF5 QbJG QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QaS Q7G QG Qan Qah Qdu QpM QaU Qbn QbK6 QbJn QDT QbA.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QaS Qa7 QTe QHr QxB Qaw Qah Qc7 Qas Qke QdL Qqo Qa6 Qmk.
Import Qj4 QfR Q5B Qao QaU.
Import QrD QeL SiteTracker QJ.
Import QaM QpM QlD QT QQ Qac QN Qaa Qab QcF QY QG Q0d Qau QaT Qa8 Qeq QbN2 QbMw QbN0 QbK6 QbJG QVs Qaq QbO Qcf Q7G Qb0 Qbu Qlt QcDd Qww Q7O QcDf QcDk.
Open Scope N_scope.
  Theorem Yhif {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yk9(set_locals ls(dec_clock x)) ->reached YeH st Yk9(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->J t.
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQU _ _ _ _ Re)(Yac _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydo _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(YfjP _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1w o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfue _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Al8:YaK(w2n a+8)(globals(set_locals ls(dec_clock x))))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoW:w2n wsF+640<=w2n a)by lia.
assert(Fl:YaZ o)by(destruct o;[exact Fin|exact I]).
exact(Yfub start _ a wsF M(Yac _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhE Yk9 _ _(proj1 Me)(YfmN input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YhiL _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvY _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcDs.
Module QcDt.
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
Import QZ.
Import alignment.
Import QcA Qcy Qau Qat Qfw Qae QaT Qa8 QT QJ QZ QaP QaQ Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa Qit Qab Qat Qae QbC QaQ Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import QbC Qau Qbs QcDa QT QJ QaT Qae Qab Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qat Qa8 Qau QaT QbC QZ Qaa.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qg7 Qau Qat Qa8 QcB Qaa Qcy QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QJ Qi7 QZ Qhf QbY Qab Qau Qfw Qa8 QbC Qae Qaa Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qao Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL QcDa QaQ Qab QT QJ QqP Qeg Qas Qhx Qat Qau Qcy Qae QZ Qa8 Qaa QaT QbC QaP QcA Q7O.
Open Scope N_scope.
  Theorem Yhig {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:Y7 s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->Yc7 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Yc7 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(YhiG off Hoff)as(spec&Member&Eoff).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya9 s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot|right];destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
unfold YU,YC in*.
apply Keep;lia.
Qed.
End QcDt.
Module QcDu.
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
Import QZ.
Import alignment.
Import QcA Qau QbO Qa0 Qfw QaT Qa8 QU QQ QT QJ QZ QaP QaQ Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import QZ QT QU Qit QQ Qab Qbl Qa0 QaQ Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import Qa0 Qau QbO Qbs QcDa QT QJ QQ QaT Qab QU QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qa0 Qa8 Qau QaT QZ.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import QQ QaX.
Import SourceSemantics.
Import Qbl Qg7 Qau Qa8 QcB QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QQ QJ Qi7 Qbl QZ QU Qhf QbY Qab Qau Qfw QbO Qa0 Qa8 Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qa0 Qbl QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qao Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL QrE QWO QcDa QaQ QQ Qab QT QJ QqP Qeg Qas Qhx Qau Qa0 QZ Qa8 QaT QU QaP Qbl QcA Q7O Qb3T QbO.
Open Scope N_scope.
  Theorem Yhih {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else record_offset row<>16/\record_offset row<>48) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yc7 s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Yc7 t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QWO.YmI _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YpX _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(YhiG off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:if in_block then True else row<>spec).
{ destruct in_block;[exact I|].
intros E;subst row;destruct Nrow as[N1 N2];destruct Hoff as[E2|E2];rewrite E2 in Eoff;contradiction. }
assert(Sp:Yl s tx(record_offset spec)=Word(Yq kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Ycla t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(Yemr s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcDu.
Module QcDv.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QN QpS QjQ Ql5 Q6e QdB Qb2 QFO.
Import alignment.
Import QAq QaK QaC QIo QbU QJa Qln Qqv Qe3 QIz QYG Qb4A Q6w Qfr Qb49 Qd6 QeN Qb48 QbKz QbL0 QbL1.
Import words alignment.
Import Qawa Qhk Qau Qa8 Qat Ql5 QdB Q6e QD2 QFO QQ QN QT QJ QU Qae Q0X QaK.
Import Parameters.
Import Qau QoL Qa8 Qat Qae QJ QZ Qab QQ QN QT QU QaP.
Import QAq QaK QaC QIo QbU QIz Q8H Qd6 QYG Qqv QbL2 QbL3 QbL4 Qln Q3n QbL6 Qb4B QcD5 Qlt QRX.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhii {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YxB s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Yemg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YxB t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzH s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0t s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yed s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yemi s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(YepG s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhX s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybi s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(Yemh s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yep9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YWq t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDj s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y09 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwP s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcDv.
Module QcDw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 QdQ Qa8 QbC QbU Qbh QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qa0 QaT Qbh Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD QDq Qas Qaa Qa0 Qbh QbC QaT Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln QBR QbU.
Import Qfr QdB QaT Qa0 QaP.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QaQ QTe Qj5 Qg8 QU QQ QZ Qae Qh5 Qaa Qad QT Qa6 QaZ Qao Qbb Qgn Qab Qa8 Qau QaK QXJ Qg7 QaC Qbh Qcw Qat QcD6 QcD5 QbLH QbKW QsM QbLL Q8d Qkf QbC Qqv QYG QdQ QcA Qbi Qcy Qlt QUi QcDg QcDe.
Open Scope N_scope.
  Lemma Yhij {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem Yhik {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhhY s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(YhiM t top0 top Ht0 Ht)as E0;subst top0.
destruct(Yfnn s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YhiM s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YhiM s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YhiM t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YC;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya9 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YhiM s h1 hp Hs1 H)as Ea;pose proof(YhiM t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YhiM s h hp Hh2 H)as Eh;subst h.
destruct(Yhij s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcDw.
Module QcDx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa Qdi Qbl.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT QZ QU Qhf QbY Qab Qau Qfw QdQ Qa8 QbC QbU QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qbl QaT Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qjq Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD QDq Qas Qaa Qdi QbC QaT Qbl Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qfw Qit.
Import Qln QBR.
Import QdB QaT QaP.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QTe Qj5 QU QZ Qh5 Qa6 QaZ Qao Qbb Qgn Qau QXJ Qg7 Qa8 Qcw Qat QcX Qb2 Qfr QaQ QaC QaK Qas QbU Qab Qg8 QT Qad Qae Qhz QQ QcD6 QcDv Qb7p Qjq QbLH QsM QbLL Q8d Qkf QbC Qqv QYG QdQ QcA Qbi Qcy Qlt QUi QDq Qdi Qbl Qaa QcDw QcDg QcDe.
Open Scope N_scope.
  Lemma Yhil spec:List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem Yhim {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhii s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YHF(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(Yd3 s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(Yeyb s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YhiM s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(YhiM t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(Yhil spec Bin)as Off.
unfold Yl in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YC;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yq mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YhiM s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(YhX s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YhiM s h1 hp Hs1 H)as Ea;pose proof(YhiM t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YhiM s h hp Hh2 H)as Eh;subst h.
destruct(Yhij s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcDx.
Module QcDy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 QlD QJ Q6M QT.
Import lemmas.
Import QT Qab QJ Qau Qi7.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QdB QaT.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qj5 Qa6 Qbb Qgn.
Import QXJ Qg7 QHr QTe QlD QT Qh5 Qeg QJ QmM Qhl Qgv Qj7 Qab Qh7 Qau QaP Qa8 Qao.
Import Parameters.
Open Scope N_scope.
  Lemma Yhin {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YiY s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
Qed.
End QcDy.
Module QcDz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD QZ QJ Q6M QT.
Import lemmas.
Import QT Qab QJ Qau Qi7 QZ.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ Qhf QbY Qab Qau Qfw Qa8 Qbh QaC Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD Qas Qbh QaT.
Import QdB Qau Qa8 QJ QZ Qab QT QaP.
Import QaC Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QdB QaT QaP.
Import SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QTe Qj5 QZ Qh5 QT Qa6 QaZ Qao Qbb Qgn Qab Qa8 Qau QXJ Qg7 QaC Qbh.
Open Scope N_scope.
  Lemma Yhio {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
End QcDz.
Module QcE0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 QdQ Qa8 QbC QbU Qbh QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qa0 QaT Qbh Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD QDq Qas Qaa Qa0 Qbh QbC QaT Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln QBR QbU.
Import Qfr QdB QaT Qa0 QaP.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QaQ QTe Qj5 Qg8 QU QQ QZ Qae Qh5 Qaa Qad QT Qa6 QaZ Qao Qbb Qgn Qab Qa8 Qau QaK QXJ Qg7 QaC Qbh Qcw Qat QcD6 QcD5 QbLH QbKW QsM QbLL Q8d Qkf QbC Qqv QYG QdQ QcA Qbi Qcy Qlt QUi QcDe QcDk.
Open Scope N_scope.
  Lemma Yhip {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem Yhiq {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhhY s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(YvY t top0 top Ht0 Ht)as E0;subst top0.
destruct(Yfnn s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvY s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvY s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YvY t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YC;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya9 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvY s h1 hp Hs1 H)as Ea;pose proof(YvY t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvY s h hp Hh2 H)as Eh;subst h.
destruct(Yhip s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcE0.
Module QcE1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa Qdi Qbl.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT QZ QU Qhf QbY Qab Qau Qfw QdQ Qa8 QbC QbU QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qbl QaT Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qjq Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD QDq Qas Qaa Qdi QbC QaT Qbl Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qfw Qit.
Import Qln QBR.
Import QdB QaT QaP.
Import QHr QOE SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QTe Qj5 QU QZ Qh5 Qa6 QaZ Qao Qbb Qgn Qau QXJ Qg7 Qa8 Qcw Qat QcX Qb2 Qfr QaQ QaC QaK Qas QbU Qab Qg8 QT Qad Qae Qhz QQ QcD6 QcDv Qb7p Qjq QbLH QsM QbLL Q8d Qkf QbC Qqv QYG QdQ QcA Qbi Qcy Qlt QUi QDq Qdi Qbl Qaa QcDe QcE0 QcDk.
Open Scope N_scope.
  Lemma Yhir spec:List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem Yhis {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhii s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YHF(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(Yd3 s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(Yeyb s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvY s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(YvY t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(Yhir spec Bin)as Off.
unfold Yl in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YC;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yq mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvY s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(YhX s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvY s h1 hp Hs1 H)as Ea;pose proof(YvY t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvY s h hp Hh2 H)as Eh;subst h.
destruct(Yhip s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcE1.
Module QcE2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 QZ QU Qaa Qfk Qbl.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 Qa8 QbU Qbu QaC QaK Qae Qaa Qat Qao Qb0 Qhv.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 Qbl QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qb0 Qbu Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD Qhv Q5B Qfk Qas Qaa Qa0 QaT Qbl.
Import Qfr Qg8 QdB Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaK QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QbU.
Import Qfr QdB QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import Q0d Qbl.
Import Qj5 Qg8 Qa6 QaZ Qbb Qgn.
Import QXJ Qg7 QHr QTe QlD QaQ QT QU QQ Qad Qh5 Qeg QJ QmM Qhl Qgv Qae Qj7 Qab Qh7 QZ QaK Qau QaP QaC Qa8 Qcw Qat Q5B Qfk Qb0 Qbu Qhv Q8d Qkf Qao Qaa.
Import Parameters.
Import Qww Qb4E Q7O QcDu QcE1 QcE0 QcDk.
Open Scope N_scope.
  Lemma Yhit {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YiY s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
Qed.
Lemma Yhiu {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):Y7 s bs tx msg f g P ->Y7 t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->Y7 t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Theorem Yhiv {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64)(sz:N):YH child ->memaddrs t=memaddrs s ->be t=be s ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) -> (forall x,YcM key sz x ->exists b len,Kx b len/\YC b len x) -> (forall Kx':word 64->N->Prop,Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx' b len) -> (forall x,YcM key sz x ->exists b len,Kx' b len/\YC b len x) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx' b len) /\ (forall b len a,owns b len \/Kx' b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2)) -> (Y7 s bs tx msg fence first owns ->Yl t tx 32=Yl s tx 32 ->storage_before s tx fence ->storage_before t tx fence) -> (Y7 s bs tx msg fence first owns ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Yc7 s tx ->Yc7 t tx) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Fr Dm Bm KR Sub QK Step StepS StepR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvY s x y Hx Hy);lia).
pose proof(Yhiu s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrm s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(Yd3 s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcM key sz x ->exists b len,(Kx b len \/mtrR b len) /\YC b len x).
{ intros x W0;destruct(QK x W0)as(b&len&Kb&C);exists b,len;split;[left;exact Kb|exact C]. }
destruct(Step(fun b len=>Kx b len \/mtrR b len)KR3 QK2 Lay Ix)as(Lt& (Sct&Ixt) &RTt&Frm&High&WarmK&Mono).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof(w2n_lt h1)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite HLm,Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YC;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(Yhit t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[apply(StepS RTs);[|exact StS]|apply(StepR RTs);[|exact RdS]]].
2:{ unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YC;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YC;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(Yd3 t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(Yhiu s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbV s msg off ->YbV t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhip s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yl s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6I s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yl in*;rewrite(Mw off Off);exact Sw.
- exact(YeU s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(Yd3 t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
Theorem Yhiw {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin OffIn Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(Yhiv head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>Yhiq s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin OffIn Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>YepQ s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;discriminate)Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhih s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;split;discriminate)Slot M T Kk V Run S0 P0)).
Qed.
Theorem Yhix {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Bin Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(Yhiv head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>Yhis s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Bin Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>YepQ s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhih s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0)).
Qed.
End QcE2.
Module QcE3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU QZ QQ QJ Q6M QT.
Import lemmas.
Import QT QQ Qaj Qab QJ Qau Qat Qi7 QZ QU.
Import alignment.
Import Qay.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QZ QU Qaj Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 QbC QbU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QcX QEU QdB QDH QeF QGh Qj9 QbC Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM Qaj QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qa0 QbC QaT.
Import Qfr Qg8 QdB Qau Qa8 Qat QJ QZ Qab QQ QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import QbU.
Import Qfr.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qj5 Qgn.
Import QXJ QlD.
Import Qh5 Qeg QmM Qgv Qj7.
Import Qj9 Q5B Qkf Qao.
Import Qas QqP.
Import Qb2s.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8.
Import QaQ QeF Qab QU QZ Qh7 Qhx QaX Qcw.
Import QTe QHr Qaj QbL Qbb Qay Qg7.
Import Qa8 QaC Qau QaT QbC Qa0 QQ Qat QcX QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU Qadp.
Import QeF QcX Qj9 Qg7 QbC.
Import QAz.
Import Qay QQf.
Import QaQ QaC Qa0 Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qat QZ Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import Qa0 QaC QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU QZ Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Qcu.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe QbCk Qard Qem Qrl QbDO Qo3.
Import QbDS QV5.
Import QdL Qqo.
Import QfR.
Import Q4L.
Import Qzk Qex QvO.
Import QPr.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qhz QiS Qje Qaqq.
Import QhQ Qjz QAt QjT Qhf QbY Qfw Qcw QeF Qj9 QQf QAz Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QbC Qa0.
Import Qa6 QbZ QSV.
Import QbM Qbq QaT Qg7 QSK QyC QO1 QQA QcB QbKQ QaC Qas QfG Qbs QaH Qfv Qhx QcX Qay QSN.
Import QTe QWM Qfr Qg8 QaQ Qj5 QcF Qb0j Qb3e Qbb Qkf QbU QaM.
Import ProtectedGlobal.
Import Q5B QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker QU QZ.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 Qdu QpM Qaj QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QbC QkC QTe QHr Qay Qc7 Qas.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Qcw Q0d QaC Qau Qa0 QaT Qa8 QbU QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 QWM QcF Qb0j QcX Qhx QJ QaP QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QZ Q5B QeF Qww Q7O QcDl QcE2.
Open Scope N_scope.
  Theorem Yhiy {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n(YD bs)+64<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 40 "k",s)=(None,t) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Hi Pre Ord Kw Run KR watch J Js.
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as(h1&os&fs&ws0&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fs _ Tl Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)(YD bs)(proj1 M)Gts Slot Kw Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Se:Yl en tx 40=Word(Yq item))by(change(Yl(Yj en)tx 40=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(EqE:Yx en=Yx s)by exact(f_equal(fun x=>(memory x,globals x))Entry).
destruct(YhiW head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Ord EqE(f_equal memaddrs Entry)(f_equal be Entry)(conj Js KR))as(Je&KRe).
set(Kx2:=fun(b:word 64)(len:N)=>Kx b len \/(b=YD bs/\len=64)).
assert(KR2:Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx2 b len)).
{ refine(Yd3 en bs tx msg fence first _ _ _ KRe).
intros b len[O|[Kb|(-> & ->)]];[left;exact O|right;exact Kb|left;exact OwnKb]. }
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(QK2:forall x,YcM(YD bs)52 x ->exists b len,Kx2 b len/\YC b len x).
{ intros a(j&Jj& ->);exists(YD bs),64;split;[right;split;reflexivity|].
unfold YC;rewrite(YoB(YD bs)52 j ltac:(pose proof(w2n_lt tx);lia)Jj).
assert(Al:aligned 3(YD bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YD bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YD bs))8 ltac:(discriminate));lia. }
destruct(Yhiw head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx2 bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 40 52 56 8)(Yq item)(YD bs)(n2w 1)rv Me Fr KR2 Sub Member ltac:(cbn;tauto)Se Fit QK2 T K V Body Je)as(Jf&KRf).
assert(KRf1:Y7 fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(Yd3 fin bs tx msg fence first _ _ _ KRf).
intros b len[O|Kb];[left;exact O|right;left;exact Kb]. }
pose proof(YI _ _ _ _ Body Me)as Mf.
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))Exit).
exact(YhiW head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mf Pre Ord EqX(f_equal memaddrs Exit)(f_equal be Exit)(conj Jf KRf1)).
Qed.
End QcE3.
Module QcE4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ Qau QbO Qa8 Qat QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw QbO Qa0 QdQ Qa8 Qbh QaC QaK Qae Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU Qeu Qel QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY QbO QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ Qbh.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qat QaK Qbs Qbi QaC Qao.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD QeG Qas QbO Qa0 Qbh QaT Qbl Qb2.
Import Qg8 Qel QdB Qau Qa8 Qbi Qat Qae QJ Qad Qab QQ QT QaP.
Import QaK QaC QcA QRX Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln.
Import QNh.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR QRX Qg8 Qel QbKt QcA QQw Qcy.
Import QbMu Qeu Qbb QaC Qbl Qbh QaK QeG Qbi QT QJ QQ Qae Qad Qab Qh7 Qhx QaX Qa0 Qat Qa8 QaT Qau QTe QdQ QbO QcD8 QcDg.
Open Scope N_scope.
  Lemma Yhiz {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhhc X hp kb) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(YfuP X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yn1 t h0 dir parts records zones Dir b len P))).
Qed.
Lemma Yhj0 {F}(t:state 64 F)bs tx msg owns X hp kb:Yj5 t bs tx msg owns(Yhhc X hp kb) ->Yj5 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YC in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhj1 {F}(t:state 64 F)top X hp kb:Y8p t top(Yhhc X hp kb) ->Y8p t top X.
Proof.
intros C ix N R b len S;apply(YfuP X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcI t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhj2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbI s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj5 s bs tx msg owns X ->Y8p s hp X -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbI t msg/\ Yj5 t bs tx msg owns X/\Y8p t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YhiM s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya9 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yuo s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhhc X hp kb).
assert(RCY:YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YhiM s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvv s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yn1 s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj5 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YhiM s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YC;lia. }
assert(IxY:Y8p s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcI s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YC b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YC in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(Yfoj s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yhiz t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(Yhj0 t bs tx msg owns X hp kb Covt).
- exact(Yhj1 t top X hp kb IxCt).
Qed.
Theorem Yhj3 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbI s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbI t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YhiM s h hp H0 H)as E;subst h.
destruct(Yhj2 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yyc s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydo s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YC in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcE4.
Module QcE5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ Qau QbO Qa8 Qat QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw QbO Qa0 QdQ Qa8 Qbh QaC QaK Qae Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU Qeu Qel QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY QbO QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ Qcy QQ Qbh.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qat QaK Qbs Qbi QaC Qao.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD QeG Qas QbO Qa0 Qbh QaT Qbl Qb2.
Import Qg8 Qel QdB Qau Qa8 Qbi Qat Qae QJ Qad Qab QQ QT QaP.
Import QaQ QaK QaC QcA QRX Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln.
Import QNh.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR QRX Qg8 Qel QbKt QcA QQw Qcy.
Import QbMu Qeu Qbb QaC Qbl Qbh QaK QeG Qbi QaQ QT QJ QQ Qae Qad Qab Qh7 Qhx QaX Qa0 Qat Qa8 QaT Qau QTe QdQ QbO QcD8 QcDk.
Open Scope N_scope.
  Lemma Yhj4 {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhhc X hp kb) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(YfuP X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yn1 t h0 dir parts records zones Dir b len P))).
Qed.
Lemma Yhj5 {F}(t:state 64 F)bs tx msg owns X hp kb:Yj5 t bs tx msg owns(Yhhc X hp kb) ->Yj5 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YC in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhj6 {F}(t:state 64 F)top X hp kb:Y8p t top(Yhhc X hp kb) ->Y8p t top X.
Proof.
intros C ix N R b len S;apply(YfuP X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcI t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhj7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbI s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj5 s bs tx msg owns X ->Y8p s hp X -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbI t msg/\ Yj5 t bs tx msg owns X/\Y8p t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YvY s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya9 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yuo s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhhc X hp kb).
assert(RCY:YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YvY s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvv s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yn1 s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj5 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YvY s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YC;lia. }
assert(IxY:Y8p s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcI s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YC b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YC in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(Yfoj s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yhj4 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(Yhj5 t bs tx msg owns X hp kb Covt).
- exact(Yhj6 t top X hp kb IxCt).
Qed.
Theorem Yhj8 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbI s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbI t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YvY s h hp H0 H)as E;subst h.
destruct(Yhj7 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yyc s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydo s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YC in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
Lemma Yhj9 {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YvY s h hp Ptr H)as E;subst h.
unfold YiJ in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcI s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcE5.
Module QcE6.
Import alignment.
Import Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import Qhf QbY Qab Qay Qau Qfw Qa8.
Import Qat QaK Qbs QZ Qaa Qhv Qfk Qj1 Qb0 Qbu Qao.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD Qad Qae QZ QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qab QJ Qau Qi7 QZ Qj1 Qfk Qbu QaK Qae Qaa Qat Qao Qb0 Qhv.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas Qay QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qb0 Qbu Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker Qj1.
Import Qab QaQ QQ Qfk.
Import Qit QSM QaP QaT QjN QCF QRz QaK Qat Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD Qhv Q5B Qfk Qas Qaa QaT Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QaP.
Import QaQ QaK Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln.
Import Qfr.
Import Qlt.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8.
Import QaQ Qab Qaa QZ Qh7 Qhx QaX.
Import QTe QHr QbL Qbb QhV Qay Qg7.
Import Qa8 Qaiq Qfk Qau QaT QQ QaK Qae Qad Qat QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qfk Qadp.
Import Qg7.
Import Qbu.
Import QhV.
Import Qb0 Qay.
Import QaQ Qau Qa8 Qj1.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import Qbs.
Import QaK.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb Qao Qat QZ Qa6 Qaa QT QnJ QaZ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaK QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq.
Import QwY Qje QiS Qjz.
Import Qos Qb0.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qaa QZ Qao QQ Qbu Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import Qcu.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe QbCk Qard Qem Qrl QbDO Qo3.
Import QbDS QV5.
Import QdL Qqo.
Import QfR.
Import Q4L.
Import Qzk Qex QvO.
Import QPr.
Import QD7 QsL.
Import Qh5 Qgn.
Import QaP QXJ QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qhz QiS Qje Qaqq.
Import QhQ Qjz QAt QjT Qhf QbY Qfw QhV Qa3 Qoa QaZ QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QbZ QSV.
Import QbM Qbq QbA6 Qos Qfk QaT Qg7 QSK Qaiq QyC QO1 QQA QcB QbKQ Qas QfG Qbs QaH Qfv Qhx Qay QSN.
Import QaK QTe Qlt Qb0 Qbu QWM Qfr Qg8 QaQ Qj5 QcF Qb0j Qb2 Qb3e Qbb QaM.
Import ProtectedGlobal.
Import Q5B Qhv QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qad SiteTracker Qae Qaa QZ.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 Qdu QpM QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qay Qc7 Qas Qhv.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d QaK Qau QaT Qa8 Qb0 Qbu Qlt QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qad Qae Qaa QWM QcF Qb0j Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QZ Q5B QbHz Qaiq QhV Qww Q7O QcDt QcE5 QcDk.
Open Scope N_scope.
  Lemma YhjA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbV s msg 152 ->YbV s msg 160 ->w2n(YD bs)+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->YbV t msg 152/\YbV t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 KT Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yo;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yq a))in Sa;change(Yl s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yl s msg off=Word(Yq r) ->(off=152 \/off=160) ->YbV s msg off ->YbV t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf6I s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yl in*;rewrite Keep;[exact Sr|rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
right;rewrite Yo by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(YeU s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjm s hp r b0 len T Seg)as Hb.
pose proof(Ap(YD bs)64 b0 len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg)as Sep.
apply Keep;[lia|unfold YU in Sep;destruct Sep;[right|left];lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
Theorem YhjB {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->w2n written<=w2n second ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n(YD bs))52 ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gl Dm Bm Around KR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(Yhj8 s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhj9 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a Ho))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply Around;right.
pose proof Fr as(Lo2&Hi2&_);change(2952790016<=w2n child)in Lo2;change(w2n child+280<=2965299200)in Hi2.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Around;right;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
2:{ exact(Yfee s t bs tx msg fence first _ KR(or_introl OwnKb)Lo Hi Gl Dm Bm Around). }
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n(YD bs)+52<=w2n a)by(intros ax Wax;lia).
exact(Yvs s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm(fun a Wa Ha=>Around a(or_intror(Ab a Wa)))Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm);[rewrite Gl;reflexivity|intros cS LoS HiS;apply Around;right;lia]|apply(Yhig s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi RdS H Ht(N.le_refl _)Dm Bm);intros ax Ha;apply Around;destruct Ha;[left|right];lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
split;[exact(YdZw s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR RM Lo Hi Gl Dm Bm Around)|].
split;[|exact(YhjA s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR hR RM HR W152 W160 Hi Dm Bm(fun a _ Ho=>Around a Ho))].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcE6.
Module QcE7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL QQu Qmu Qbb QaYU QTG Qyo Q9V Qay QDn Qaiu QtD Qaiv.
Import extra.
Import ffi.
Import QT QN QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ QbO Qa8 QlD QaU Qod Q6M Qab Qau QaD Qi7 Qay.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Import Qak Qaj QQ QaX.
Import SourceSemantics.
Import QaT Qfq QeS QU Qax Qac Qak Qaj Qhf QaD QbY Qab Qay Qau Qfw QbO QdQ Qa8 QbU Qgm Qbh QaC Qao.
Import asm.
Import Qko QkC Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import QaU Qak Qbj Qac.
Import Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfO SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qax SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QKY Qhx Qbe Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QIk Qxu QEU QGR QdB QDH QeF QaT Qbh Qau QLw QaM QaX Qfq QeS Qhf QbY QbO QdQ Qa8 Qjt QhD Ql1 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt QcU Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qav.
Import Classical.
Import Qec QbL Qkm QeL Qo3.
Import Qo7 Qbc QDD Qow QL7 QDX Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import QaD.
Import Qit QSM Qaj QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qbe Qav Qb12 Qb14 Q8c Qc7 QaM Qax Qak Qiz QlD Q5B Qas QbO Qbh QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 QauG Qjt QJ Qab QQ QN QT QU QaP Qgm.
Import QaQ QaC QbU Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import QbU.
Import Qfr.
Import SiteTracker QaU ProtectedGlobal Qak.
Import Q0d.
Import Qj5 Qgn.
Import QXJ QlD.
Import Qh5 Qeg Qbe QmM Qgv Qj7 Qh7 Qgm.
Import QUK Q5B Qao.
Import Qas Qac QauV QqP Qxu Q6t QPV QeF Qb2s.
Import QU Qa6 Qmk Qax Qrl QaD QaP Qab Qhl.
Import Qarr.
Import QatS Quz Qec Qaj QdB QBR Qg8.
Import Qay Qbb.
Import QaQ QeS QaNk QMA QaNl Q9U QaNn QaNo.
Import Qjt Qmu.
Import QTe QdQ QbO QHr Qg7.
Import Qa8 Q8z QtD Qbh Qg2 QTC QajE QaC Qau QaT QQ QhD Ql1 QT QJ QN.
Import Ast HostMemory.
Import Qa3 Qoa QcU Qbj.
Import QLu QIL QbU Qgm Qadp.
Import QeF Qg7.
Import QUK.
Import Qait Qay Q7s.
Import QajJ Q3H Qaiu QajT QaQ Qbh QaC Qau Qa8 QR0 Qaj6 Q8z.
Import QaT.
Import Qajb Qb9k Qbs.
Import Qg2 Qxx QtD QTC QajF Qb9g Qb9m QaD QMA Q46 Q39 Qyo.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qav Qak Qc7 QkC Qax QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qec Qa6 QN QT QnJ Qbe QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC Qbh QU2.
Import Qhz QlD Qi7 Qo3.
Import QjZ.
Import QDC QjT QaR QRI Qwf.
Import Qbq.
Import Qb4S QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import QG3 Quz.
Import Qav.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QfO QeL QZO.
Import QbF2 QaD Qbj.
Import QPa QPO Qoz Qtb QbL Qak QBF Qcu QsL QU5 Qa4 Qab.
Import QaU Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import Qbc QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qax Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Qcu.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe QbCk Qard Qem Qrl Qec QbDO Qo3.
Import QbDS QV5.
Import QdL Qqo.
Import QfR.
Import Q4L.
Import Qzk Qex QvO.
Import QPr QPv QbAV Q0Z QB6.
Import QUD QD7 QsL QG3.
Import Quz QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qhz QiS Qje Qaqq.
Import QhQ Qjz QAt QjT Qfq QeS Qhf QbY Qfw Qjt QeF QhD Ql1 QUK Qait Q7s Q3H Qxx QajJ Qa3 Qoa QcU Qgm QLu.
Import QIL.
Import Qbe Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QTC Qg2.
Import Qod Qa6 QbZ QSV.
Import QbM Qbq Qyl QaT QR0 QSt QtD Qajt Qg7 QSK Q8z Qaiv Qmu QyC QO1 QQA QcB QbKQ QaC Qas QfG Qbs QaH Qfv Qhx Qay QSN.
Import QTe QWM Qfr Qg8 QaQ Qj5 QcF Qb0j Qbh Qb3e Qbb QbU QaM.
Import ProtectedGlobal.
Import QaD Q5B QxB Qbc QnJ Q8c QHr QlD QbO Qau Qa8 QbJ9 Qab Qbj QF5 QdQ QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qac SiteTracker Qak QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qax Qc7 Qav Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq QdQ Qi7 Qgm QkC QTe QHr Qay Qc7 Qas QaD.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d QaC Qau QaT Qa8 QbU Qav QF5 QxB QaMl Qax QQ Qdu QaQ Qj5 Qfr Qg8 QbO Qbh Qac QWM Qbc Qbj QcF Qb0j Qak Qhx QJ QaP QfO QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao Q5B QeF Q3H Qod QaU Q6M Qww Q7O QcE3 QcDl QcE6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem YhjC {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run watch J Ps.
pose proof(fun x y Mx Eq Dm Bm Px=>@YhiW _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm Px)as Same.
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t M Data D B Ps).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Pe:J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(Same s en M Before _(reached_byte_order _ _ _ _ At)Ps).
rewrite(proj2 Me);exact(eq_sym(proj2 M)). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>set(ent:=entry)in*end.
assert(Sk:FLOOKUP(globals ent)(strlit "sk_buf")=Some(ValWord(YD bs)))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YD bs)));rewrite Ge;exact Buf).
pose proof(YRb ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=YD bs)by(now injection Id).
destruct(YjT ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around).
assert(Ment:mapped ent)by exact Me.
pose proof(Same en ent Me eq_refl eq_refl eq_refl Pe)as(Jent&KRent).
destruct(evaluate_invariants _ _ _ _ Make)as(Dz&_&Bz&_).
destruct(YhjB head ent z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ment Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gz Dz Bz Around KRent Jent)as(Jz&KRz).
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mz:mapped z)by exact(YI _ _ _ _ Make Ment).
assert(Mu:mapped u)by exact Mz.
pose proof(Same z u Mz eq_refl eq_refl eq_refl(conj Jz KRz))as(Ju&KRu).
assert(Key:Ya u(strlit "k")(YD bs))by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yhiy head u mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu Fr Sub OwnKb Hi Pre Ord Key Write KRu Ju)as(Jm&KRm).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(Same mid t Mm All D B(conj Jm KRm)).
Qed.
Theorem YhjD {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)r:mapped s ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(getcode,s)=(r,t) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Good watch J Ps.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YhjC head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR rv M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Ps).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_get_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8K Ypy dispatch_nonfee_closed(Yh guestFn_get_code)s(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QcE7.
Module QcE8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qaa QaM Qab QJ QG QQ QN QT Qac QaH Qfv Qah ProtectedGlobal Qa2.
Import Qhx Q0j QSN QPL QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qac Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qb0 Qa8 Qao Qbu.
Import panSem.
Import QHr Qau Qa8 QlD QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau Qi7 Qbu Qaa Qao Qb0.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qah Qeg Qgv Qoz QhQ QBg QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QdK QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qa2.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qb0 Qbu Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 QJ Qab QQ QG QN QT QaP.
Import QaQ Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF QdK Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa2 QPL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B QVG QWO Qh7 Qhx.
Import QaT.
Import QbMw QTe QxB QnJ Q8c QHr QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qac SiteTracker Qaa Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qah Qdu QpM QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d Qau QaT Qa8 QbMw Qcf QWO Qb0 Qbu Qlt Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH QG.
Import QhQ QF5 QxB QaMl QPL QQ Qdu QaQ Qj5 Qfr Qg8 Qaa Qac Qah QWM QcF Qb46 QBg Qb0j Qhx QaU QJ QaP QN QT Qab.
Import ProtectedGlobal.
Import Qao QcD4 Q0j QbN2 QdK Qa2 QcDd Qww Q7O QcDf.
Open Scope N_scope.
  Theorem YhjE {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)(set_locals ls(dec_clock x)) ->QJ.entry_call x(strlit "acct_empty")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Enter Run Fin KRw Fr Pre Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct(YcN x t(strlit "acct_empty")args _ ls rt o Cx ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Y3t(w2n hp)_ t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
destruct(Y3s _ t _ Me(ex_intro _ hp(conj H Al))Run I)as(h2&Hp2&At).
rewrite Ht in Hp2;injection Hp2 as<-.
pose proof(YYf _ t hp v Me H Cap Run)as Keep.
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals(set_locals ls(dec_clock x)))key).
{ intros key K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbN key _(YbK key 5)(Yh guestFn_acct_empty)(Keys key K)_ t _(proj1 Me)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmI _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YT3 input ctxt s0 k _ t _ v D Re High Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAq _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYD _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YhiL _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YmI _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcE8.
Module QcE9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU QQ QJ QaU Q6M QT.
Import lemmas.
Import QT QQ Qab QJ Qau Qat Qi7 QU Qbl.
Import alignment.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qaq.
Import SourceSemantics.
Import Qbl QaT QG Qdp QU Qac Qhf QbY Qab Qau Qfw Qa8 QbU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaq Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qdp Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qbl QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QdK QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qaq QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas QaT Qbl.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ Qab QQ QG QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import Q0d.
Import Qgn.
Import QXJ Qg7.
Import Qh5 QmM Qgv Qj7.
Import Q7L.
Import QyC QO1 QQA QcB QbKQ Qas QfG Qbs QaH Qfv QSN.
Import QWM Qfr Qj5 QcF QdK Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC Qbl QaQ Q5B Qh7 Qhx Qdp Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qaq Qac SiteTracker Qcf QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 QG Qdu QpM QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Qcw Q0d QaC Qau QaT Qa8 QbU Qcf Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH QG.
Import QhQ QF5 QxB QaP QaMl QaU QJ QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qac QWM Qaq QcF Qb0j QU QT Qab.
Import ProtectedGlobal.
Import Qao QcDD QdK Qdp Qhx Qww Q7O QcE2.
Open Scope N_scope.
  Theorem YhjF {F}{Ex:word 64->N->Prop}(root:prog 64)(head en u z:state 64 F)q xs b ls rt r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64):Yhhk root ->mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) ->reached root en q u ->YN q(strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,z) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock u)) /\Y7(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J z/\Y7 z bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src M Addr Fr Sub Fit QK At Here Enter Run Fin watch J(Js&KR).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_htab_set)in Id;subst b.
destruct(YcN u z(strlit "htab_set")xs _ ls rt r(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof(YbD _ en q u _ xs _ ls rt At Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mc.
destruct(Yhhn _ en _ Src(proj1 M)Inside)as(field&holder&tab&k&Fd&E).
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
destruct Fd as[->| ->];unfold YEW in E;cbn[YWn]in E;destruct E as(G&_&Slot&T&Kk&V).
- rewrite Gts in G;injection G as<-.
pose proof(Yhhm _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(Yhiw head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 8 20 24 32)tab key(n2w 1)v Mc Fr KR Sub ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit QK T Kk V Run Js).
- rewrite Gbs in G;injection G as<-.
pose proof(Yhhm _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(Yhix head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR YaJ tab key(n2w 1)v Mc Fr KR Sub ltac:(apply in_or_app;right;left;reflexivity)Slot Fit QK T Kk V Run Js).
Qed.
End QcE9.
Module QcEA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qaa QaM QY Qab QJ QG QQ QN QT Qac QaH Qfv Qah ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qc7 Qea Qdr ProtectedGlobal.
Import Parameters.
Import Qa7 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac Qhf Qan QbY Qab Qau Qfw QbO.
Import Qbs Qaa Qb0 Qa8 Qaq QcY Qao Qbu.
Import panSem.
Import QHr Qau QbO Qa8 QlD QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau Qi7 Qbu Qaa Qao Qb0.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qea Qc7 QG Qdr QKY QDl Qhx QGD Qan Qah Qa7 Qcr Qeg QcY Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QbL Qkm QeL Qo3.
Import Qcr Qan Qo7 QDD Qb0 Qbu Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ Qa7 QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qan Qdr Qea Qc7 Qcr QaM Qiz QlD Q5B Qas QbO Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 QJ QY Qab QQ QG QN QT QaP.
Import QaQ Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B QVG Qh7 Qhx.
Import QaT.
Import QbMw QTe QxB QnJ Q8c Qaw QHr QlD QbO Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qea Qc7 Qdr QG Qan Qah Qcr Qdu QpM QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QkC QTe QHr Qaw Qah Qas QdL Qqo Qa6 Qmk.
Import Qj4 QfR Q5B Qao QrD QeL QaM QpM QlD Qac Qab QcF Q0d QaQ Qau QaT Qa8 QbMw QVs QbO Qcf Qb0 Qbu Qlt Qa7 Qbb.
Import QGD ProtectedGlobal.
Import Q6M QaU.
Import SiteTracker QxB.
Import QT QN QJ QG QQ QY Qc7 Qdr Qea Qaq Qcr Qan Qaa QhQ QaP Qagi.
Import QbN2 QbKO QbN5 QbIM QbKM QDl QcY QcDd Qww Q7O QcDf QcDk.
Open Scope N_scope.
  Theorem YhjG {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YwJ(set_locals ls(dec_clock x)) ->reached YeH st YwJ(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) -> (forall v,reached(Yh guestFn_ws_get_account_optional)(set_locals ls(dec_clock x))YLz v ->Yb6 v Yc1 Yc0 YG) -> (forall cell,w2n bsF<=w2n cell ->Ykf(Ylf(w2n cell+8))(set_locals ls(dec_clock x)) ->Yfn1(set_locals ls(dec_clock x))cell) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys KL Dec KRw Hc Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YwJ)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQU _ _ _ _ Re)(Yac _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydo _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfgd _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1w o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfuk _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Fl8:Ykf(Ylf(w2n a+8))(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoN:w2n nib+64<=w2n a)by lia.
exact(Yfn6 _ t a nib o(proj1 Me)LoN LoS(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))Fl8 KL(Dec a Lo Fl8)Run Fin). }
pose proof Hc as Cw.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(RTk:Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ destruct(YAq _ bs tx msg fence first hp _ KRw H)as(oK&fK&wK&BlK&TlK&WlK&GK&FrG).
apply(FrG t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYD _ bs tx msg fence first hp _ oK fK wK KRw(or_introl Pre)H GK a C)as(Lo&Hi).
exact(Band a Lo Hi). }
refine(conj _ RTk).
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YhiL _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvY _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEA.
Module QcEB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qad QaM QY Qab QJ QG QQ QN QT Qac QaH Qfv Qah ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 Qea Qdr ProtectedGlobal.
Import Parameters.
Import Qa7 QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac Qhf Qan Qar QbY Qab Qau Qfw.
Import Qbs Qa8 QcY Qao.
Import panSem.
Import QHr Qau Qa8 QlD Qad QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qea Qc7 QG Qdr QKY QBI Qhx QGD Qan Qah Qa7 QyI Qxq Qeg QcY Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ Qa7 QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qan Qdr Qea Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c Qaw QHr QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ QY Qad Qac SiteTracker Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qea Qc7 Qdr QG Qan Qah Qdu QpM QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe QHr Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B QrD QeL QpM QlD QcF Q0d QaQ Qau QaT Qa8 Qcf QGD Q6M.
Import SiteTracker.
Import Qagi.
Import Qbb.
Import Qgb QvB.
Import QbIM.
Import QbKM QiP QfG Qdr Qea.
Import QaCn QbL Qc7 Qa7.
Import Qan Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qab QaH.
Import Qac Qdu Qao Qxq QF5 QxB.
Import Qhx Qhf QaM QhQ QT QkC QBI QaMl Qaw Qah QaP QQ QWM QcY Qaqw Qgv QJ QY QN QaU QG Qad QbKN QyI Qar QbKO.
Import Qao QbN6 QcDB QyI Qww Q7O QcEA.
Open Scope N_scope.
  Theorem YhjH {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YwJ(set_locals ls(dec_clock x)) ->reached YeH st YwJ(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy -> (forall v,reached YwJ(set_locals ls(dec_clock x))Yws v ->YZ v) ->FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YwJ)in Id;subst b.
assert(Bs:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(YYt input ctxt s0 k D)as Roots.
pose proof HJ as((_&_&Tb&_) &_);pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(Fl0:Ykf(Ylf 0)(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[lia|exact Cap]]).
assert(KL:=Yful start _ M Bs Re).
assert(Nib:forall p u,reached YwJ(set_locals ls(dec_clock x))p u ->FLOOKUP(globals u)YQM=Some(ValWord nib))by(intros p u R0;exact(proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R0)))).
exact(YhjG input ctxt s0 k head x t child args YwJ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib D Re Rst Room Sp Keys KL(fun cell _ Fl=>Yfn5 start _ cell M Bs Roots Re Fl Arenas)KRw(Yhhi start _ t child nib o 0 sp M Bs Roots Re Fr ltac:(lia)ltac:(lia)Nib Fl0 KL Spx SpC Arenas Run Fin)Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
Qed.
End QcEB.
Module QcEC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC Qaq QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qaq Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6M QT.
Import extra.
Import QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qaq SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpM QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR QrD QeL QpM QlD QcF Q0d Qau QaT Qa8 Q6M.
Import SiteTracker.
Import Qbb.
Import Qgb QvB.
Import QiP QfG.
Import QaCn QbL Qc7.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdu Qao QF5 QxB.
Import Qhx Qhf QaM QhQ QT QkC QaMl QaP QWM Qaqw Qgv Qaq QJ.
Import Qao QbKP.
Open Scope N_scope.
  Lemma YhjI q xs:YN q(strlit "ws_get_account_optional")xs ->Yfn7 q=true.
Proof. destruct q;cbn[YN];try contradiction;intros[->_];apply bool_decide_spec;reflexivity. Qed.
End QcEC.
Module QcED.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qad QaM Qdg QY Qab Qaj QJ Qaf QG QQ QT QaH Qfv Qah Qai ProtectedGlobal.
Import Qhx Qan QSN QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qai.
Import words.
Import QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Import lemmas.
Import Qaw Qaj Qhf Qan Qar QbY Qab Qau Qfw.
Import Qbs Qa8 Qaq QcY Qao.
Import panSem.
Import QHr Qau Qa8 QlD Qad QQ QJ QaU Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qaf.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY QBI Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QGl QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz Qci QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qaf Qau Qa8 QJ Qad QY Qab QQ QG QT QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c Qaw QHr QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qaf Qaq QY Qad SiteTracker Qcf.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qan Qah Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe QHr Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B QrD QeL QpM QlD QcF Q0d QaQ Qau QaT Qa8 Qcf QGD Q6M.
Import SiteTracker.
Import Qagi.
Import Qbb.
Import Qgb QvB.
Import QbIM QGl.
Import QbKM QiP QfG.
Import Qci.
Import QaCn QbL Qc7 Qa7.
Import Qan Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qdu Qao Qdg QF5 QxB.
Import Qhx Qhf QaM QhQ QT QkC QBI QaMl Qaw Qah QaP QQ QWM QcY Qai Qaqw Qaf Qgv Qaq QJ QY QaU QG Qad Qar QbKO.
Import Qao QbKP Qww Q7O QcEC QcEB.
Open Scope N_scope.
  Theorem YhjJ {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en x t depth after:state 64 HostMemory.HostMemory)q(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth root en ->reached YeH st root en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached root en q x ->YN q(strlit "ws_get_account_optional")args ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->lower<=clock t ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRw Enter Run Fin Time Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Bs:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(YbD _ en q x _ args b ls rt At Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YwJ)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _ Re Inside)as ReW.
pose proof(reached_trans _ _ _ _ _ _ Rst0 Inside)as RstW.
assert(Arenas:forall v,reached YwJ(set_locals ls(dec_clock x))Yws v ->YZ v).
{ intros v Visit.
pose proof(Yxf _ _ _ _ Visit)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yli YIr start v Yws lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M Bs U P eq_refl(reached_trans _ _ _ _ _ _ ReW Visit)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yfn9 start after depth x child q(proj1 M)AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(YhjI q args Here))as(sp&Spx&SpC).
exact(YhjH input ctxt s0 k head x t child args YwJ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib sp D ReW RstW Room Sp0 Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
Qed.
End QcED.
Module QcEE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas QfQ Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QaV QJ Qaf QG QQ QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan QSN QWM QbD QbU Qao QxB QlD Qbn QHr QF5 QTe.
Import alignment.
Import QaV Qai.
Import words.
Import QT QJ Qaf QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj Qhf Qan QbY Qab Qau Qfw.
Import Qbs QbU QaC Qa8 Qcw Qaq QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QQ QJ QaU Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU QbD Qaq Qac Qaf.
Import Qbn Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QaV QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ QcZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QU Qad QbL Qkm QeL Qo3.
Import Qan Qo7 Qbc QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QDM QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT Qawe.
Import Qfr Qb48 Qg8 QdB Qaf Qac Q8b Qb4h Qau Qa8 Qat QJ Qad QY Qab QQ QG QT QU QaP Qb4i.
Import QaQ QaC QbU Qcw Qb4j Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d QUi.
Import Qdg QbD QWM QSR Qfr Qj5 QfQ QcF Qb0j Qb3e Qkf QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB Qbc QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 QcZ QfZ Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qaf Qaq QY Qad Qac SiteTracker Qcf QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qan Qah Qdu QpM Qaj QaU Qbn QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Qb7Q QTe QHr Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B QrD QeL QpM QlD Qcw QcF Q0d QUi QaC Qat QaQ Qau QaT Qa8 QbU Qcf QGD Q6M.
Import SiteTracker.
Import Qagi.
Import Qbb.
Import Qgb QvB.
Import QbKM QiP QfG.
Import QaCn QbL Qc7 Qa7.
Import Qan Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import QbD Qac QfZ Qdu Qbc QcZ Qbn Qao Qdg QF5 QxB.
Import Qhx Qhf QaM QhQ QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qaf Qgv Qaq QJ QY QaU QG Qad QbKO.
Import Qo3.
Import Qa6 Qbb Qgn.
Import QXJ Qg7 QUi QHr QTe QlD Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 Qcw Qa8 Qau Q5B Qkf.
Import Q7L QaC QbU Qas QaT QaP.
Import Qj5 QfQ Qat Qfr Qg8 Qah QWM Qb0j.
Import Qao.
Import Qhx.
Import Qdu QbD Qbc QcZ Qaj Qab QY QJ Qaq Qbn QaU QfZ QQ QG Qaf Qac Qbs QcB QaQ QU QT Qad ProtectedGlobal QcF.
Import QcDD QcDC Qb3q QSR QaV Qww Q7O QcE8 QcE9 QcED QcDl.
Open Scope N_scope.
  Theorem YhjK {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):Yhhk root ->Ye8 Yme(YeoZ Yhhj 7)root=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth root en ->reached YeH st root en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(root,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src Checked D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(YhiW head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Leaves:forall q f xs u b ls rt o z,Yhhj f=true ->reached root en q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,z) ->Yah o ->lower<=clock z ->Q call ->Q z).
{ intros q f xs u b ls rt o z Leaf At Here Enter call Ev Flow Cut Live.
unfold Yhhj in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Setter|Empty]|Ws];apply bool_decide_spec in Setter||apply bool_decide_spec in Empty||apply bool_decide_spec in Ws.
- subst f;exact(YhjF root head en u z q xs b ls rt o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key Src Men Addr Fr Sub Fit QK At Here Enter Ev Flow Live).
- subst f;pose proof(YbD _ en q u _ xs b ls rt At Here Enter)as Inside.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cu.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct Live as(Jc&KRc).
exact(YhjE input ctxt s0 k head u z child xs _ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR D(reached_trans _ _ _ _ _ _ Re Inside)Enter Ev Flow KRc Fr Pre Ord Jc).
- subst f;destruct Live as(Jc&KRc).
exact(YhjJ root input ctxt s0 k head en u z depth after q child xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib lower D AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRc Enter Ev Flow Cut Fr Own Pre BsA ArrF BsW Ord Jc). }
assert(Plan:Yej root en Q root).
{ apply(Y1X root en Q Yme(YeoZ Yhhj 7)root Men Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Men At)as Ms.
exact(Same s z Ms(YdD no_reads YhH p Pure s z o(proj1 Ms)Ev)Dm Bm Live).
- intros site f args Good Here x body ls rt o z At Live Enter Ev Flow.
pose proof(YbD root en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yeoa root en Q lower Yhhj Men Same Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x))(path_mapped _ _ _ _ Men At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
assert(Fl:YaZ r)by(destruct r;[exact Fin|exact I]).
exact(Plan en r t(reached_root _ _)Pen Run Fl).
Qed.
End QcEE.
Module QcEF.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qah QgV QmJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QfG QaH QJ QY Qa4 QaR Qab QU QaC.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Qai.
Import Q0J Qah QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QaU QbD Qaq QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Q9i Qard Qem.
Import QeL SiteTracker.
Import QbCq Qa4 Qbn QT QU Qgn QfR QaM QQ Qrl Qbb.
Import ProtectedGlobal.
Import QN QaP Qad.
Import alignment.
Import Qan QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbD QY Qo3 QN QT QJ QG QQ QaT Qad Qab QU Qh7 Qhx Qcw QaX Qat Qbc Qaj Qac QbL Qbb Qay.
Import extra.
Import QT QN QY QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QlD QaU Q6M QqD Qi7.
Import QaV Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Qa7 QQ QY QaX Qad Qaq Qah QaT QG QU Qac Qaj Qhf Qan QbY Qab Qay Qau Qfw Qa8 QbU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU QbD Qaq Qac.
Import Qbn Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QaV QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ QcZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qaq QbL Qkm QeL Qo3.
Import Qo7 Qbc QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qg7.
Import SiteTracker.
Import Qa7 QDM.
Import Qit QSM Qaj QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT Qawe.
Import Qfr Qb48 Qg8 QdB Qac Q8b Qb4h Qau Qa8 Qat QJ Qad QY Qab QQ QG QN QT QU QaP Qb4i.
Import QaQ QaC QbU Qcw Qb4j Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import QbU.
Import Qfr.
Import SiteTracker QaU ProtectedGlobal.
Import Q0d.
Import Qj5 QfQ Qgn.
Import QXJ QUi QlD.
Import QcZ Qh5 Qeg QmM Qgv Qj7 Qh7.
Import Q5B Qkf Qao.
Import Qas Qac QqP Q5r Qb2s.
Import QU Qa6 Qmk Qrl QaP Qab Qhl.
Import QY Qarr.
Import QatS Qaj QdB QBR Qg8 QQw.
Import Qay Qbb.
Import QaQ Qcw.
Import QTe QHr Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa QcZ.
Import QLu QIL QbU Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 QaYE QcY.
Import Qbs.
Import QbD.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import Qaq QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao Qat Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QU2.
Import QDC.
Import QRI Qwf.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBF Qcu.
Import QU5.
Import Qkt.
Import Qa9F.
Import QE6 Qa3D.
Import QPj.
Import Q9i Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import QdL Qqo.
Import QfR.
Import Q4L.
Import Qzk Qex QvO.
Import QPr.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qhz QiS Qje Qaqq.
Import QhQ Qjz QAt QjT Qa7 Qhf QbY Qfw Qcw QcY Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QbZ QSV.
Import QbM Qbq QaT Qg7 QSK QyC QO1 QQA QcB QbKQ QaC Qas QfG Qbs QaV QaH Qfv Qai Qhx Qay QSN.
Import QTe Qdg QbD QWM QSR Qfr Qg8 QaQ Qj5 QfQ QcF Qb0j Qb3e Qbb Qkf QbU QaM.
Import ProtectedGlobal.
Import Q5B QxB Qbc QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 QcZ QfZ Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QqD.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qcf QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 QG Qan Qah Qdu QpM Qaj QaU Qbn QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Qb7Q QTe QHr Qay Qas QrD QeL QpM QlD Qcw QqD Q0d QUi QaC Qau QaT Qa8 QbU Qcf.
Import QF5.
Import QaQ Qj5 QfQ Qat Qfr Qg8 Qb3q QSR QaV QcF Qb0j Qbn Qhx.
Import Qab.
Import Qao Q5B QcDA Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import QfZ QcZ Qbc Qdu QbD Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv Qaq QJ QY QN QaU QG Qad QbKO.
Import Qao Q7L QaC QbU Qas QaT Qat.
Import Qhx.
Import Qdu QbD Qbc QcZ Qaj Qab QY QJ Qaq Qbn QaU QfZ QQ QG Qac Qbs QcB QaQ QU QN QT Qad ProtectedGlobal QcF.
Import QcDD QcDE Qb3q QSR QaV QqD QcDF Qww Q7O QcE7 QcEE QcDl.
Open Scope N_scope.
  Lemma YhjL {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->R t.
Proof.
intros Ms At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
pose proof(YI _ _ _ _ B Ms)as Mu.
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-.
pose proof(YI _ _ _ _ Z Mu)as Mz.
match goal with|-R ?endp=>exact(RS z endp Mz eq_refl eq_refl eq_refl(Tail v u z o B AtT Z Flow))end.
- pose proof(YI _ _ _ _ B Ms)as Mu.
injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp Mu eq_refl eq_refl eq_refl(Raised exn u B))end.
Qed.
Theorem YhjM {ExtraR:word 64->N->Prop} input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth(Yh guestFn_validate_authorization_checks)en ->reached YeH st(Yh guestFn_validate_authorization_checks)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written -> (forall p u,reached(Yh guestFn_validate_authorization_checks)en p u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YD bs))) ->evaluate(Yh guestFn_validate_authorization_checks,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(root:=Yh guestFn_validate_authorization_checks)in*.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(@YhiW _ ExtraR head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Fl:YaZ r)by(destruct r;[exact Fin|exact I]).
assert(At0:reached root en(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail)en)by(unfold root;rewrite<-validate_shape;apply reached_root).
pose proof Run as Run0;unfold root in Run0;rewrite validate_shape in Run0.
refine(YhjL Q Same root en(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail en t r Men At0 _ Run0 Fl).
intros b ls rt Enter.
pose proof(YbD _ en _ en _ _ b ls rt At0 ltac:(split;reflexivity)Enter)as Inside.
assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Ydv en(strlit "get_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Men)Enter Lk eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
assert(Pcall:Q(set_locals ls(dec_clock en)))by exact(Same en(set_locals ls(dec_clock en))Men eq_refl eq_refl eq_refl Pen).
assert(Callee:forall o u,evaluate(Yh guestFn_get_account,set_locals ls(dec_clock en))=(o,u) ->Yah o ->Q u).
{ intros o u Ev Good.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YhjK(Yh guestFn_get_account)input ctxt s0 k head _ u depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(Yhhl _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Inside)(reached_trans _ _ _ _ _ _ Rst0 Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Good ltac:(lia)Pcall). }
split.
- intros v u z o Ev AtT Z Flow.
pose proof(Callee _ _ Ev I)as Qu.
pose proof(YI _ _ _ _ Ev(path_mapped _ _ _ _ Men Inside))as Mu.
set(e1:=set_var(strlit "a")v(set_locals(locals en)u))in*.
assert(Me1:mapped e1)by exact Mu.
pose proof(Same u e1 Mu eq_refl eq_refl eq_refl Qu)as Qe1.
assert(LeavesC:forall q f xs x b0 ls0 rt0 o0 z0,Yhhp f=true ->reached validate_tail e1 q x ->YN q f xs ->QJ.entry_call x f xs b0 ls0 rt0 ->let call:=set_locals ls0(dec_clock x)in evaluate(b0,call)=(o0,z0) ->Yah o0 ->0<=clock z0 ->Q call ->Q z0).
{ intros q f xs x b0 ls0 rt0 o0 z0 Leaf Atq Hq En0 call Ev0 Fl0 _ Live.
apply bool_decide_spec in Leaf;subst f.
pose proof(YbD _ e1 q x _ xs b0 ls0 rt0 Atq Hq En0)as In0.
pose proof(reached_trans _ _ _ _ _ _ AtT In0)as Full.
pose proof(path_mapped _ _ _ _ Men Full)as Mc.
pose proof(entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Me1 Atq))En0)as Id;change(b0=Yh guestFn_get_code)in Id;subst b0.
exact(YhjD head call z0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o0 Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord(SkAll _ _ Full)Ev0 Fl0 Live). }
assert(Plan:Yej validate_tail e1 Q validate_tail).
{ apply(Y1X validate_tail e1 Q Yme(YeoZ Yhhp 7)validate_tail Me1 Same).
- intros p Pure s o1 z1 Atp Live Ev1 Flow1;destruct(evaluate_invariants _ _ _ _ Ev1)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Me1 Atp)as Ms.
exact(Same s z1 Ms(YdD no_reads YhH p Pure s z1 o1(proj1 Ms)Ev1)Dm Bm Live).
- intros site f args Good Here x body ls1 rt1 o1 z1 Atx Live En1 Ev1 Flow1.
exact(Yeoa validate_tail e1 Q 0 Yhhp Me1 Same LeavesC 7 _ _ _ _ _ _ _ _ _ Good Atx Here En1 Ev1 Flow1(N.le_0_l _) (Same x(set_locals ls1(dec_clock x))(path_mapped _ _ _ _ Me1 Atx)eq_refl eq_refl eq_refl Live)).
- exact validate_tail_checked. }
exact(Plan e1 o z(reached_root _ _)Qe1 Z Flow).
- intros ex u Ev;exact(Callee _ _ Ev eq_refl).
Qed.
End QcEF.
Module QcEG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv Qah Qai ProtectedGlobal.
Import Qhx Qan Qay QSN Qak QWM QbU Qao QxB QlD Qbn QHr QF5 QTe.
Import alignment.
Import Qay QaV Qai.
Import words.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qa7 Qak Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qac Qak Qaj Qhf Qan Qeq QbY Qab Qay Qau Qfw.
Import Qbs QbU QaC Qa8 Qcw QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD Qad QQ QJ QaU Q6M QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau QqD Qi7 QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qak Qac.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QvK QpC Qvq QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qut Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QaV QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf Qeq QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QM4 QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel QHc LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko QcV SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL QcV Qo3.
Import Qan Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan QcV Qc7 QaM Qak Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q7A QbJH Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qay Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg QqD.
Import QN QT QJ QY Qad Qac SiteTracker Qak.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP QcV Qc7 Q7G QG Qan Qah Qdu QpM Qaj QaU Qbn QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M.
Import Qa7 QTe QHr Qay Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 Q5B.
Import QrD QcV QeL SiteTracker.
Import QpM QbJd QqD Q0d QaC QaT QbU Qeq Qau Qa8 QlD Q8c QaM QfR Qcw Q7G QbJH Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ Qdg QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qac Qah QWM Qb0j Qak Qbn Qhx QaU QJ QaP QN Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QG QkC QcF QaV QY Qad Q7A.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QT QN QfG QaH QJ QY Qa4 QaR Qab Qak.
Import Qao Qac FrameIterationWork Qaj.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 Qut Qbn QfR QaM Qrl.
Import QvK QeL.
Import ProtectedGlobal Qi7.
Import Ql8 Qak QbL Qo3 QaU.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qaj Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB QY Qay Qas Qab Qac QaP QqP Qbb Qcw Qb2s.
Import Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 Qeq QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb Qao Qat Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QU2.
Import QlD Qi7 QqD.
Import QDC.
Import QRI Qwf.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBF Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import Qbn Qjz QAt QjT QaV QaX QbY Qfw Qa8 Qcw Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 QbZ QSV.
Import QbM Qbq QaC QaT Qau Qat QbU Qay Qg7 QSK Q5B Qeq Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import Q7G SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ QT QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv QJ QY QN QaU QG Qak Qad QbKO.
Import Qao Q7L QaC QbU Qas QaT Qat.
Import Qhx.
Import Qdu Qab Qbn QaU QQ QG Qac Qbs QcB QaQ QN QT ProtectedGlobal QcF.
Import Qad QsC QDK QDT QJ QY Qak QcDF QcDG Q7A Qi7 Qaj QlD QaV QqD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDH QbIU QcDF Qak QqD QcDV Qww Q7O QcDr QcDl QcDs QcEF.
Open Scope N_scope.
  Theorem YhjN input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YEe s ->reached QG.entry_call start YeH st ->reached YeH st YEe s ->reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth YEe s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) -> (forall q u,reached YEe s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->forall o,evaluate(YEe,s)=(o,t) ->YaZ o ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t.
Proof.
intros D start Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o Run Flow Time watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@YhiW _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
pose proof(@warm_safe HostMemory.HostMemory)as Safe.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yk9,One)))by(vm_compute;reflexivity).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
pose proof Run as Run0.
destruct selection_ast as(A&B&C&Dd&E&G).
rewrite A in Run;destruct(YhiB _ _ _ _ _ Run Flow)as[(_& ->)|(w1&_&_&Edge1&Next)];[exact Js|].
rewrite B in Next;destruct(YhiB _ _ _ _ _ Next Flow)as[(_& ->)|(w2&_&_&Edge2&Capture)];[exact Js|].
assert(Path:lreach YEe s YmJ s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
pose proof(Yaa _ _ _ _ Path)as R0.
rewrite C in Capture.
refine(Yhho J SameJ YEe s(strlit "rec")One(strlit "recover_authority")[Yts]Yfkp s t o Ms ltac:(rewrite<-C;exact R0)_ Capture Flow).
intros b ls rt Enr.
pose proof Enr as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
pose proof(YbD _ s YmJ s _ _ Yk9 ls rt R0 ltac:(rewrite C;split;reflexivity)Enr)as Rrec.
pose proof(path_mapped _ _ _ _ Ms Rrec)as Mrec.
assert(RecJ:forall o0 u,evaluate(Yk9,set_locals ls(dec_clock s))=(o0,u) ->Yah o0 ->J u).
{ intros o0 u Ev Fin0.
exact(Yhif input ctxt s0 k head s u child[Yts]Yk9 ls rt o0 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel Rrec)(reached_trans _ _ _ _ _ _ Rtl Rrec)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Enr Ev Fin0 Fr Own Pre BsA ArrF BsW Ord(SameJ s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Js)). }
split.
2:{ intros ex u Ev;exact(RecJ _ u Ev eq_refl). }
intros v u z o1 Ev Rt Et Fl1.
pose proof(YI _ _ _ _ Ev Mrec)as Mu.
set(mid:=set_var(strlit "rec")v(set_locals(locals s)u))in*.
assert(Mmid:mapped mid)by exact Mu.
pose proof(SameJ u mid Mu eq_refl eq_refl eq_refl(RecJ _ u Ev Logic.I))as Jmid.
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some v)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Dd in Et;destruct(YhiB _ _ _ _ _ Et Fl1)as[(_& ->)|(w3&V3&Nz3&Edge3&Sq)];[exact Jmid|].
assert(NzV:v<>ValWord(n2w 0)).
{ intros ->.
assert(V0:eval mid(Yfkm Yfkp)=Some(ValWord(n2w 0)))by(rewrite rec_guard;cbn[eval lookup_kvar];rewrite Rec;vm_compute;reflexivity).
rewrite V0 in V3;injection V3 as Ew;exact(Nz3(eq_sym Ew)). }
pose proof(reached_child _ _ _ _ _ _ Rt ltac:(rewrite Dd;exact(Ytz _ _ _ _ Edge3)))as R2.
destruct(YdHp _ _ _ _ _ Sq)as[(r& -> &Wr)|(check&Warm&Ck)].
{ exfalso;destruct r as[| | | |rv|tag ex|ev];cbn[YaZ Yah]in Fl1;try contradiction.
- exact(QbIU.standalone_no_return mid z _ _ rv ltac:(unfold YR2 in Wr;exact Wr)).
- subst tag;exact(Safe mid z ex(proj1 Mmid)Wr). }
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeN kk(YR2,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhie input ctxt s0 k head s u zw child v bw lsw rtw(Some(panSem.Return vw))Yk9 ls rt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtl R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Ev NzV(EvAll _ _ Rt)Enw Bodyw Logic.I Js)as(key0&Ek&Jw&KRw&Words).
subst v.
set(Q:=fun x:state 64 HostMemory.HostMemory=>J x/\Y7 x bs tx msg fence first(YkK owns key0)).
assert(Same:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 ->Q x0 ->Q y0).
{ intros x0 y0 Mx Eq Dm Bm;exact(@YhiW _(fun _ _=>False)head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcM key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YC b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
rewrite E in Ck.
refine(Yhho J SameJ YEe s(strlit "ok")One(strlit "validate_authorization_checks")[Yts;Var Local(strlit "rec")]Yfkq check z o1 Mc ltac:(rewrite<-E;exact R3)_ Ck Fl1).
intros fn ll shape Env.
destruct(Ydv check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof(YbD _ s Y7q check _ _ _ ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
pose proof(reached_trans _ _ _ _ _ _ Rtl Rv)as RtV.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YD bs))).
{ intros p0 u0 Rr;pose proof(reached_trans _ _ _ _ _ _ RtV Rr)as Ru.
exact(Yhhq input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
assert(ValJ:forall r y,evaluate(Yh guestFn_validate_authorization_checks,env)=(r,y) ->Yah r ->J y).
{ intros r y RunV Fin.
pose proof(YaP _ _ _ _ Rv)as Clock;pose proof RunV as RunV1;unfold env in RunV1,Clock;rewrite Run0,RunV1 in Clock;cbn[snd]in Clock.
exact(proj1(YhjM input ctxt s0 k head env y depth after r child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV Fin ltac:(lia)Qv)). }
split.
2:{ intros ex y RunV;exact(ValJ _ y RunV eq_refl). }
intros vv y z2 o2 RunV Rt2 Et2 Fl2.
pose proof(ValJ _ y RunV Logic.I)as Jy.
pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
set(last:=set_var(strlit "ok")vv(set_locals(locals check)y))in*.
assert(Ml:mapped last)by exact My.
pose proof(SameJ y last My eq_refl eq_refl eq_refl Jy)as Jl.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yfkq ltac:(vm_compute;reflexivity)last z2 o2(proj1 Ml)Et2)as Df.
destruct(evaluate_invariants _ _ _ _ Et2)as(Dfm&_&Bfm&_).
exact(SameJ last z2 Ml Df Dfm Bfm Jl).
Qed.
End QcEG.
Module QcEH.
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
Import QZ.
Import alignment.
Import QcA Qcy Qau QbO Qat Qfw Qae QaT Qa8 QT QJ QZ QaP QaQ Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa Qit Qab Qat Qae QbC QaQ Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import QbC Qau QbO Qbs QcDa QT QJ QaT Qae Qab Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qat Qa8 Qau QaT QbC QZ Qaa.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qg7 Qau Qat Qa8 QcB Qaa Qcy QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QJ Qi7 QZ Qhf QbY Qab Qau Qfw QbO Qa8 QbC Qae Qaa Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qao Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL QcDa QaQ Qab QT QJ QqP Qeg Qas Qhx Qat Qau Qcy Qae QZ Qa8 Qaa QaT QbC QaP QcA Q7O QbO.
Open Scope N_scope.
  Theorem YhjO {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:Y7 s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->w2n tx+72<=w2n hp ->Yc7 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Yc7 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi TxHp(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(YhiG off Hoff)as(spec&Member&Eoff).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya9 s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot| |right];destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydo s hq row b len Ready Seg)as(_&SpH).
unfold YU,YC in*.
apply Keep;lia.
Qed.
End QcEH.
Module QcEI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas QfQ Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan Qay QSN QWM QbU Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qay QaV Qai.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj Qhf Qan Qeq QbY Qab Qay Qau Qfw.
Import Qbs QbU QaC Qa8 Qcw QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QQ QJ Q6M QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau QqD Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC Qvq QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QaV QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf Qeq QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QM4 QjN Qhz QLU QaB QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel QHc LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko QcV SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL QcV Qo3.
Import Qan Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker QaB Qac.
Import Qab QaC QbU QaQ Qa7 QDM QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan QcV Qc7 QaM QaB QaZ Qiz QlD Q5B Qas QaT Qawe.
Import Qfr Qb48 Qg8 QdB Qac Q8b Qb4h Qau Qa8 Qat QJ Qad QY Qab QQ QG QN QT QU QaP Qb4i.
Import QaQ QaC QbU Qcw Qb4j Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q7A QbJH Q0d QUi.
Import Qdg QWM Qfr Qj5 QfQ QcF Qb0j Qb3e Qkf QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaB QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qay Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg QqD.
Import QN QT QJ QY Qad Qac SiteTracker QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 QcV Qc7 Q7G QG Qan Qah Qdu QpM Qaj QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M Qb7Q.
Import Qa7 QTe QHr Qay Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 Q5B.
Import QrD QcV QeL SiteTracker.
Import QpM QbJd QW4 Qtj QqD Q0d QUi QaC QaT QbU Qeq Qau Qa8 QlD Q8c QaM QfR Qcw Q7G QbJH Qzk QaB.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ Qdg QF5 QxB QaMl QQ Qdu QaQ Qj5 QfQ Qat Qfr Qg8 Qac Qah QWM Qb0j Qhx QJ QaP QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QG QkC QcF QaV QY Qad Q7A.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QT QN QfG QaH QJ QY Qa4 QaR Qab QU.
Import Qao Qac FrameIterationWork QaB Qaj.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 QfR QaM Qrl.
Import QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbL Qo3.
Import Qj5 QfQ Qg8 Qa6 QaZ Qgn.
Import QXJ QUi QHr QTe QlD QaQ QaB Qaj Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qkf Qao.
Import QdB QY Qay Qas Qab QU Qac QaP QqP Qbb Qcw Q5r Qb2s.
Import QQw Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 Qeq QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao Qat Qa6 QaB QN QT QnJ QaZ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QU2.
Import QlD Qi7 QqD.
Import QDC.
Import QRI Qwf.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBF Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz Qkf.
Import Qfv Qhz QiS Qje Qaqq.
Import Qjz QAt QjT QaV QaX QbY Qfw Qa8 Qcw Qa3 Qoa QaZ QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QsC Qmk Qao.
Import MessageFields QaB.
Import QG5.
Import Qab.
Import Qa6 QbZ QSV.
Import QbM Qbq QaC QaT Qau Qat QbU Qay Qg7 QSK Q5B QcDA Qeq Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import Q7G SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv QJ QY QN QG Qad QbKO.
Import Qao Q7L QaC QbU Qas QaT Qat.
Import Qhx.
Import Qdu Qab QQ QG Qac Qbs QcB QaQ QU QN QT ProtectedGlobal QcF.
Import Qad QsC QDK QDT QJ QY QcDG Q7A Qi7 Qaj QaB QaZ Qtj QlD QaV QqD Qww Q7O QcDr QcDl QcEF.
Open Scope N_scope.
  Lemma YhjP {F} key sh f args q(s t:state 64 F)body ls rt val u:evaluate(DecCall key sh f args q,s)=(None,t) ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->QJ.child_run(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Proof.
intros E Enter B;pose proof Enter as(vs&A&L&Tick).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A,L in E.
destruct(clock s=?0)eqn:T0 in E;[apply N.eqb_eq in T0;contradiction|].
rewrite fix_clock_evaluate in E;rewrite B in E.
destruct(_&&_)%bool eqn:Sh in E;[|discriminate E].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
exact(QJ.continuation_run key sh f args q s body ls rt val u Enter B S T).
Qed.
Theorem YhjQ {ExtraR:word 64->N->Prop} input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib key0:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YEe s ->reached QG.entry_call start YeH st ->reached YeH st YEe s ->reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth YEe s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) -> (forall q u,reached YEe s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->Ya s(strlit "authority")(n2w 0) ->evaluate(YEe,s)=(None,t) ->lower<=clock t ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(YkK owns key0) /\ w2n key0+20<=dimword 64/\(forall a,YcM key0 20 a ->YC key0 24 a).
Proof.
intros D start Rsel Visit Rtail AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Run Time Chosen Nz watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>J u/\Y7 u bs tx msg fence first(YkK owns key0)).
assert(Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(@YhiW _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(Yfkr _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(Yfkr _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YEe s YmJ s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YH1 _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhp _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yk9,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Yts]Yk9 ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite YejG in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(Yfkr _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YM6 _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeN kk(YR2,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YH1 _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhp _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite YejG in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(Yfkr _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3s _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
  pose proof(Yaa _ _ _ _ Path)as R0.
pose proof(reached_child _ _ _ _ _ _ R0(YhjP _ _ _ _ _ s _ Yk9 ls One _ z Capture0 Enr Recover))as R1.
pose proof(reached_child _ _ _ _ _ _ R1 ltac:(rewrite Dd;exact(Ytz _ _ _ _ Edge3)))as R2.
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
assert(Env:QJ.entry_call check(strlit "validate_authorization_checks")[Yts;Var Local(strlit "rec")]fn ll shape)by(exists vv;auto).
pose proof(YbD _ s Y7q check _ _ fn ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
  destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhie input ctxt s0 k head s z zw child(ValWord key0)bw lsw rtw(Some(panSem.Return vw))Yk9 ls One written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtail R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Recover ltac:(intros Ez;injection Ez as Ez;exact(Nz Ez)) (EvAll _ _ R1)Enw Bodyw I Js)as(key&Ek&Jw&KRw&Words).
injection Ek as<-.
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
  pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Look2 as L2.
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(Ydv check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcM key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YC b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
pose proof(reached_trans _ _ _ _ _ _ Rtail Rv)as RtV.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtail))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YD bs))).
{ intros p0 u0 R;pose proof(reached_trans _ _ _ _ _ _ RtV R)as Ru.
exact(Yhhq input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
pose proof(YaP _ _ _ _ Rv)as Clock;rewrite Run0,RunV in Clock;cbn[snd]in Clock.
destruct(YhjM input ctxt s0 k head env y depth after(Some(panSem.Return ok))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV I ltac:(lia)Qv)as(Jy&KRy).
  pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
pose proof(Same y last My eq_refl eq_refl eq_refl(conj Jy KRy))as Ql.
assert(Ml:mapped last)by exact My.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(Same last fin Ml Df Dfm Bfm Ql)as Qf.
pose proof(YI _ _ _ _ Assign0 Ml)as Mf.
pose proof(Same fin(YcU check fin(strlit "ok"))Mf eq_refl eq_refl eq_refl Qf)as Qe.
destruct(Same(YcU check fin(strlit "ok"))(YcU s(YcU check fin(strlit "ok"))(strlit "rec"))Mf eq_refl eq_refl eq_refl Qe)as(Jt&KRt).
exact(conj Jt(conj KRt(conj Fit Words))).
Qed.
End QcEI.
Module QcEJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfQ QfG Qbs Qae Qaa QaM Qab QJ QG QQ QT QaH Qfv ProtectedGlobal.
Import Qhx QaG QSN QPL Qv5 QWM Qao QxB QlD QHr QF5 QbA QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qa8 Qao.
Import panSem.
Import QHr Qau Qa8 QlD Qae QQ QJ Q6M QT.
Import extra.
Import QT QQ Qab QJ Qau Qi7 Qae Qaa Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QbA QaP Qao.
Import Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg QbA.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker.
Import Qab QaQ QDM QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT Qawe.
Import Qfr Qb48 Qg8 QdB Q8b Qb4h Qau Qa8 Qae QJ Qab QQ QG QT QaP Qb4i.
Import QaQ Qb4j Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d QUi.
Import QaG QWM Qfr Qj5 QfQ QcF Qb0j Qb3e Qkf QaM.
Import ProtectedGlobal.
Import QPL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qa8 QbJ9 Qab Qv5 QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker Qae Qaa.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qdu QpM QbJn QDT QbA.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M Qb7Q QkC QTe QHr Qc7 Qas.
Import Qke QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d QUi Qau QaT Qa8 Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH QG.
Import QbA QhQ QF5 QxB QaMl QPL QQ Qdu QaQ Qj5 QfQ Qfr Qg8 Qae Qaa QWM Qv5 QcF Qb0j Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao.
Import Qww Q7O QcDl QcDk.
Open Scope N_scope.
  Theorem YhjR {F}{ExtraR:word 64->N->Prop}(head x t:state 64 F)(child:word 64)f args body ls rt r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped x ->YF x child ->YH child ->owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->owns(n2w 88)(w2n bs+80-88) ->Yp2 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J(set_locals ls(dec_clock x)) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Active Fr Own Order Pre Fee Enter Run watch J Js KR.
pose proof Js as((_&Gr&_&_) &_).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&L1&L2&L3&L4&L5&_).
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Away;exact(YhE body(set_locals ls(dec_clock x))a(proj1 M)(YTt x _ _ _ _ _ child a(proj1 M)Active Away Fee Enter) (_,_)(reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a<w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite !Yo in Eq by(destruct Jj as[->|[->| ->]];try destruct I as[<-|[<-|[<-|[<-|[]]]]];change(dimword 64)with 18446744073709551616;lia).
destruct Jj as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[]]]]];lia. }
refine(YhiV head(set_locals ls(dec_clock x))t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Order _ _ D B Cw KR Js).
- intros h H;pose proof(YvY _ h hp H Ptr)as E;subst h.
exists hp;split;[exact Top|split;[exact A|split;[lia|split;[exact Cap|exact Low]]]].
- intros key InK;exact(G key(or_intror InK)).
Qed.
End QcEJ.
Module QcEK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QQ QJ QT QcF QxB.
Import SourceSemantics Parameters.
Import QHr Qfr Qg8 QlD Qae Qad.
Import QpM SiteTracker QTe.
Import Q5B QcCu Qbb Qas Qao.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfw Qae QaT Qa8 QQ QT QJ QaP QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import QT Qit QQ Qab Qae Qad QaQ Qln QBR Qfr Qg8.
Import QHr SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import QTe QaT QVG.
Import extra.
Import ffi.
Import QT QJ Qo3.
Import panSem.
Import QHr Qau Qa8 QlD Qad Qae QQ QJ Q6M QT.
Import lemmas.
Import Qae Qad QQ Qab Qau Qi7.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qae Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qxh Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Qc7 Qiz.
Import Qln.
Import Q0d.
Import Qj5 Qgn.
Import QXJ.
Import QHr QTe.
Import Qh5 Qeg QmM Qgv Qj7 Qh7.
Import Q5B.
Import Qa3 Qoa.
Import ProtectedGlobal.
Import QLu QIL Qg7 Qhx Q6M QcDL Qa6 Qmk Qhl.
Import Qarr.
Import QatS QdB QBR Qau QaT Qa8 QaQ QT QJ QQ Qab Qb0j QaP Qad Qae QlD Q8c QaM QxB Qbb Qrl Qao.
Import SiteTracker.
Import Qfr Qg8 QbMw QVG Qww Q7O QcDb.
Open Scope N_scope.
  Theorem YhjS {F}{ExtraR:word 64->N->Prop}(hw s mid:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(hp:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->Yn s hp ->Yn mid(Yab hp(n2w 24)) ->w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yy ->YdV s mid(w2n hp)23 ->(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) ->registered_scan_tables mid bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI mid msg ->memaddrs mid=memaddrs s ->be mid=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J mid/\Y7 mid bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord Fr H Top Size Cells Names Live D Bm watch Outside J(((Layout& (Sc&Ix) &Pair&Words) &Ps&StS&RdS) &KR).
pose proof(Yvh s written second hp Pair H)as Floor.
assert(Al:aligned 3(Yab hp(n2w 24))=true)by exact(Ymf _ _).
split.
2:{ destruct(YAq s bs tx msg fence first hp _ KR H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 mid(Yab hp(n2w 24))Top Al ltac:(lia)(Names(strlit "bs")ltac:(discriminate))(Names(strlit "ts")ltac:(discriminate))D Bm).
intros a C;destruct(YYD s bs tx msg fence first hp _ old fresh warm KR(or_introl Pre)H G a C)as(_&Hi).
exact(Cells a(or_introl Hi)). }
split;[split;[|split;[exact Live|split]]|].
- refine(YRl written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s mid hp _ _ Layout Ix Ms H Top Al ltac:(lia)_ D Bm _).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvs s mid written second hp _ Pair H Top Al ltac:(lia)D Bm);[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<-(Words a W);apply Cells;destruct(Outside a W);[left|right];lia.
- pose proof(proj1 Sc)as(hS&_&_&_&HS&_&_&L1S&L2S&L3S&L4S&L5S&_).
pose proof(eq_trans(eq_sym HS)H)as EhS;injection EhS as EhS;subst hS.
split;[|split;[apply(YEq s mid tx fence StS D(Names(strlit "ts")ltac:(discriminate)));intros cS LoS HiS;apply Cells;left;lia|apply(YGw s mid tx hp _ RdS H Top ltac:(lia)D Bm ltac:(lia));intros ax Ha;apply Cells;left;exact Ha]].
apply(YhhK s mid _ _ _ _ _ _ _ _ _ _ _ _ _ hp(Yab hp(n2w 24))Ps);[|exact H|exact Top|exact Al|lia|exact Fr].
split;[intros k I;apply Names;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate|split;[exact D|split;[exact Bm|split;[exists hp,(Yab hp(n2w 24));split;[exact H|split;[exact Top|lia]]|]]]].
intros c[Lo|Hi];apply Cells;[left;exact Lo|right;lia].
Qed.
End QcEK.
Module QcEL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY QT QaV Qbn QaU QcF Qbj QxB.
Import SourceSemantics Parameters.
Import QHr QbJD Qfr Qg8 QlD Qad Qbj.
Import QpM SiteTracker QTe.
Import Q5B QbJB Qbb Qas Qao QcCw.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfw QaT Qa8 QY QQ QT QJ QaP QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import QT Qit QQ Qac Qab Qad QaQ Qln QBR Qfr Qg8.
Import QHr Qaq SiteTracker QaU QG ProtectedGlobal QlD QJ Qa8 Qau.
Import QTe QaT.
Import extra.
Import ffi.
Import QT QY QJ Qo3.
Import panSem.
Import QHr Qau Qa8 QlD Qad QQ QJ QaU Q6M QT.
Import lemmas.
Import Qad QQ Qaj Qab Qau Qi7 QaV.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import QaT QG Qac Qaj Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qbj Qac.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QaV QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qdc Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas.
Import QDM.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb15 Qb14 Qb1J Qc7 Qiz Qawe.
Import Qb48 Q8b Qb4h Qb4i.
Import Qb4j Qln.
Import Q0d.
Import Qj5 QfQ Qgn.
Import QXJ.
Import QUi QHr QTe.
Import Qh5 Qeg QmM Qgv Qj7 Qh7.
Import Q5B Qkf.
Import Qa3 Qoa.
Import ProtectedGlobal.
Import QLu QIL Qg7 Qhx Q6M QcDL Qa6 Qmk Qhl.
Import Qarr.
Import QatS Quz Qaj QdB QBR Qau QaT Qa8 QaQ Qbn QaU Qb0j QaP Q8c QxB Qbj Qbb Qrl Qao.
Import Qfr Qg8.
Import QrD QeL SiteTracker QJ.
Import QaM Qaq QpM QlD QT QQ Qac Qab QG QkC QcF QY Qad QcCw QbJd QbJD QbJB QaV QcDT Qww Q7O QcEK QcDl.
Open Scope N_scope.
  Theorem YhjT {F}{ExtraR:word 64->N->Prop}(head start hs:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)lower:mapped start ->reached QG.entry_call start Yi7 hs ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in let Q:=fun u0:state 64 F=>J u0/\Y7 u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t) ->forall q s o t,YbpF q=true ->lreach Yi7 hs q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Q s ->Q t.
Proof.
intros M Rv Pre Ord Fr Own watch Outside J Q Writer q s o t Mark Lex Run Good Cut Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(YhiW head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(YfjL start s q(proj1 M)(reached_trans _ _ _ _ _ _ Rv Visit)Mark)as ->.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rv Visit))as Ms.
pose proof Qs as(((_&Scan&_&_) &_) &_).
destruct(YfjG s t o bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Ms Scan Own Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
pose proof(reached_byte_order _ _ _ _ PubReached)as Bm.
pose proof(YhjS head s mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp Ms Pre Ord Fr H Top Size Cells Names Live D Bm Outside Qs)as Qm.
assert(At:lreach Yi7 hs YVX mid)by exact(Yp9 _ _ _ _ _ _ Lex Site).
assert(Qf:Q fin).
{ refine(YEy YVX mid Q(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))Mm Same0 _ _ publish_code_set_code_only o fin Qm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
apply bool_decide_spec in Write;subst f.
pose proof(Yp9 _ _ _ _ _ _ At V)as Caller.
pose proof(Yp9 _ _ _ _ _ _ Site V)as Inner.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Inner)Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite Run,Body in Later;cbn[snd]in Later.
exact(Writer p(strlit "set_code")args x body loc sh z final set_code_writer_nowarm Caller Here En Body Out ltac:(lia) (Same0 x(set_locals loc(dec_clock x))(path_mapped _ _ _ _ Mm(Yaa _ _ _ _ V))eq_refl eq_refl eq_refl P)). }
exact(Same0 fin t(YI _ _ _ _ Pub Mm)(f_equal(fun z=>(memory z,globals z))End)(f_equal memaddrs End)(f_equal be End)Qf).
Qed.
End QcEL.
Module QcEM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QJ QG QQ QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan Qay QSN QWM QbU Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qay Qai.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj Qhf Qan QbY Qab Qay Qau Qfw.
Import Qbs QbU QaC Qa8 Qcw Qaq QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QQ QJ QaU Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QqD Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qey Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QU Qad QbL Qkm QeL Qey Qo3.
Import Qan Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ Qad QY Qab QQ QG QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qay Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QqD.
Import QT QJ Qaq QY Qad Qac SiteTracker Qcf QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qey Qc7 QG Qan Qah Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe QHr Qay Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B QrD QeL Qey QpM QbJd QlD Qcw QcF QqD Q0d QaC Qat QaQ Qau QaT Qa8 QbU Qcf QGD Q6M.
Import SiteTracker.
Import Qagi.
Import Qbb.
Import Qgb QvB.
Import QbKM QiP QfG.
Import QaCn QbL Qc7 Qa7.
Import Qan Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qac Qdu Qao Qdg QF5 QxB.
Import Qhx Qhf QaM QhQ QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv Qaq QJ QY QaU QG Qad QbKO.
Import Qo3.
Import Qgn.
Import QXJ Qg7 QHr QTe QlD Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 Qcw Qa8 Qau Q5B.
Import Q7L QbU Qas QaT.
Import Qj5 Qat Qfr Qg8 Qah QWM Qb0j.
Import Qhx QcB QaQ QcDD QxB QpM QG QkC QcF QbJd.
Import QT QU Qao Qex QaH FrameIterationWork QJ Qab.
Import QaC Qbs QQ ProtectedGlobal QY.
Import Qaq Qac.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU Qad SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu QcDC.
Import list rich_list.
Import Qko QDK Qey QcDD QcDC QqD Qaj QbL QdB QY Qay Qas Qab QU Qac QaP QqP Qbb Qcw Qb2s.
Import Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qat QT Qa7 QcY QJ QG.
Import Ast HostMemory.
Import Qa3 Qoa QY Qah.
Import QLu QIL Qaq QbU Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 Qan QcY.
Import Qbs.
Import QG QaM QbM.
Import ProtectedGlobal Qdg QaH Qaj.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao Qat Qa6 QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC QU2.
Import Qhz QlD Qi7 QqD Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq Qai.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qaq Qtb QbL QBF Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Q9i Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG.
Import Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Q9i Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ Qdu Qdg Qjz QAt QjT Qc7.
Import ProtectedGlobal Qa7.
Import Qaj QaX Qac Qhf QbY Qfw Qa8 Qcw QcY Qa3 Qoa QLu.
Import Qaq QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QY QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qah QG Qa6 Qan Qai QT QaM QbZ QQ QSV QJ.
Import QbM Qbq Qad QaC QaT Qau Qat QbU Qay Qg7 QSK Qbb Q5B QaU Q6M QcDG QcDQ Qww Q7O QcE7 QcEE.
Open Scope N_scope.
  Theorem YhjU {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth Yi7 hs ->reached YeH st Yi7 hs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in forall q f xs u b ls rt o t,(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->lreach Yi7 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord watch J q f xs u b ls rt o t Which Path Here Enter call Ev Fin Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Yjq _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Yf2 f _ _ _ _ xs Path Here)as InA.
pose proof(YbD _ hs q u f xs b ls rt Ru Here Enter)as Inside.
destruct valid_body_getter_args as(A1&A2);destruct getter_lookups as(L1&L2).
destruct Which as[->| ->].
- rewrite A1 in InA;destruct InA as[<-|[]].
destruct(Ydv u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(YhjK(Yh guestFn_account_exists)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_intror eq_refl)))account_exists_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
- rewrite A2 in InA;destruct InA as[<-|[]].
destruct(Ydv u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(YhjK(Yh guestFn_get_pre_state_account)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_introl eq_refl)))getter_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
Qed.
Theorem YhjV {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->reached YeH st Yi7 hs -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in forall q xs u b ls rt o t,lreach Yi7 hs q u ->YN q(strlit "get_code")xs ->QJ.entry_call u(strlit "get_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord watch J q xs u b ls rt o t Path Here Enter call Ev Fin Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ hs q u _ xs b ls rt(Yaa _ _ _ _ Path)Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Rsth Inside)as Rt.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Visit Rt))as Mc.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit Rsth)(Yaa _ _ _ _ Path))))Enter)as Id;change(b=Yh guestFn_get_code)in Id;subst b.
pose proof(Yhhq input ctxt s0 k st _ call bs D Visit Rt(KeysB _ _ Rt))as Buf.
exact(YhjD head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord Buf Ev Fin Live).
Qed.
End QcEM.
Module QcEN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QaV QJ QG QT QaH Qfv QU Qai ProtectedGlobal.
Import Qhx Qan QSN QWM QbU Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import QaV Qai.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QY QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU Qaj Qhf Qan QbY Qab Qau Qfw.
Import Qbs QbU QaC Qa8 Qcw QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QJ Q6M QT.
Import extra.
Import QT Qad Qaj Qab QJ Qau Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qad QY.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QaV QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaC QbU QaQ Qa7.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qau Qa8 Qat QJ Qad QY Qab QG QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ QY Qad SiteTracker QU.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 QG Qan Qdu QpM Qaj QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe QHr Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B QrD QeL QpM QlD Qcw QcF Q0d QaC Qat QaQ Qau QaT Qa8 QbU QGD Q6M.
Import SiteTracker.
Import Qagi.
Import Qbb.
Import Qgb QvB.
Import QbKM QiP QfG.
Import QaCn QbL Qc7 Qa7.
Import Qan Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qdu Qao Qdg QF5 QxB.
Import Qhx Qhf QaM QhQ QT QU QkC QaMl QaP QWM QcY Qai Qaqw Qgv QJ QY QG Qad QbKO.
Import Qo3.
Import Qa6 Qbb Qgn.
Import QXJ Qg7 QHr QTe QlD Qh5 Qeg QmM Qai Qhl Qj7 Qh7 Qcw Qa8 Qau Q5B.
Import Q7L QaC QbU Qas QaT QaP.
Import Qj5 Qat Qfr Qg8 QWM Qb0j.
Import Qao.
Import Qhx.
Import Qdu Qaj Qab QY QG Qbs QcB QaQ QU QT Qad ProtectedGlobal QcF.
Import QJ Qgv QcDE QaV QcDD Qww Q7O QcEE.
Open Scope N_scope.
  Theorem YhjW {ExtraR:word 64->N->Prop}(R0:prog 64)input ctxt s0 k(head e0 fin0 en t depth after:state 64 HostMemory.HostMemory)r0(v:panSem.v 64)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth R0 e0 ->reached YeH st R0 e0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(R0,e0)=(r0,fin0) ->lower<=clock fin0 ->reached R0 e0(Yh guestFn_get_account)en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run0 Cut At Ev watch J Pen.
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run0,Ev in Clock;cbn[snd]in Clock.
exact(YhjK(Yh guestFn_get_account)input ctxt s0 k head en t depth after(Some(panSem.Return v))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(Yhhl _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(reached_trans _ _ _ _ _ _ Rst0 At)U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev I ltac:(lia)Pen).
Qed.
End QcEN.
Module QcEO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 QdQ Qa8 QbC QbU QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD QDq Qas Qaa Qa0 QbC QaT Qb2.
Import Q6w Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM QrE.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qfw Qit.
Import Qln QBR.
Import QdB Qa0.
Import QOE SiteTracker.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QcD6 QbLH QbLL QdQ Qcy Qlt QUi QcX QcA Qb2 Qfr Qas QbC Qqv Qg8 QYG QsM Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 QaT QbU.
Import QbKV QrE QHr QTe QlD QaQ QT QU QQ Qad Qh5 Qeg QJ QmM Qhl Qgv Qae Qj7 Qab Qh7 Qcw QZ Qa8 QaK Qau QaP Qbi QaC Qj9 Qat Q8d Qkf Qao Qaa.
Import QcDe QcDz QcDh QcD5 Q6w.
Open Scope N_scope.
  Theorem YhjX {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->Yemm s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) /\ (exists hp row,Yn t hp/\Yq row=dst/\YaD t hp row).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Strong Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhhY s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Strong Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &_&RCt&FrK).
destruct(YpX s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(YhiN t top0 top Ht0 Ht)as E0;subst top0.
pose proof(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(Yfnm s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(Yd3 s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YhiN s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YhiN s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YhiN t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YC;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya9 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|split;[intros h1 h2 Hs1 Ht2;pose proof(YhiN s h1 hp Hs1 H)as Ea;pose proof(YhiN t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1|exists top,mv;exact(conj Ht(conj Am Rm))]].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YhiN s h hp Hh2 H)as Eh;subst h.
destruct(Yhio s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEO.
Module QcEP.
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
Import QZ.
Import alignment.
Import QcA Qcy Qau QbO Qa0 Qfw Qae QaT Qa8 QU QQ QT QJ QZ QaP QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import QZ QT QU Qit QQ Qab Qae Qa0 QaQ Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QcDL.
Import panSem.
Import Qa0 Qau QbO Qbs QcDa QT QJ QQ QaT Qae Qab QU QZ Qh7 Qhx.
Import lemmas.
Import Parameters.
Import Qa0 Qa8 Qau QaT QZ.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qg7 Qau Qa8 QcB Qcy QaT.
Import extra.
Import ffi.
Import Qo3 QlD Q6M QT QQ QJ Qi7 QZ QU Qhf QbY Qab Qau Qfw QbO Qa0 Qa8 Qae Qao Qcy.
Import asm.
Import Qko QkC.
Import alist.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qa0 QaT Qau QLw QaM QaX Qhf QbY QbO Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz.
Import Qln.
Import QdB.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QTe QlD.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qao Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL QrE QWO QcDa QaQ QQ Qab QT QJ QqP Qeg Qas Qhx Qau Qa0 Qcy Qae QZ Qa8 QaT QU QaP QcA Qb3T Q7O Q6w QbO.
Open Scope N_scope.
  Lemma YhjY {F}(u:state 64 F)tx spec dst:Yc7 u tx ->(record_offset spec=16 \/record_offset spec=48) ->Yl u tx(record_offset spec)=Word dst ->Yemm u spec dst.
Proof.
intros(hq&Hq&Rd)Off Sl;right.
intros hp row H Ad Rr.
destruct(Rd _ Off)as(r0&S0&R0).
rewrite Sl in S0;injection S0 as Ed.
pose proof(QWO.YmI _ hp hq H Hq)as E;subst hq.
pose proof(Ya9 u hp hp row r0 Rr(YaQ u hp r0 R0)ltac:(congruence))as E;subst row.
exact R0.
Qed.
  Theorem YhjZ {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yl s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yc7 s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) -> (exists hp row,Yn t hp/\Yq row=dst/\YaD t hp row) ->Yc7 t tx.
Proof.
intros RT Tin O1648 Slot M T Kk V Run(hq&Hq&Rd)SlotK(top&mv&Ht&Am&Rm).
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QWO.YmI _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YpX _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top2&Ht2&At2&Span)).
pose proof(QWO.YmI _ top2 top Ht2 Ht)as E1;subst top2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(N.eq_dec off(record_offset spec))as[Eo|Ne].
- exists mv;split;[|exact Rm].
rewrite(SlotK off Hoff),Eo,Slot,Am;reflexivity.
- destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(YhiG off Hoff)as(peer&Pin&Eoff).
destruct(List.In_nth_error tx_rows peer Pin)as(j&Nj).
assert(Neq:spec<>peer)by(intros E;subst peer;exact(Ne(eq_sym Eoff))).
assert(Sp:Yl s tx(record_offset peer)=Word(Yq kept))by(rewrite Eoff;exact Sk).
exists kept;split.
+rewrite(SlotK off Hoff);exact Sk.
+apply(Ycla t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(Yemr s t bs tx msg fence first owns false spec dst key value ret peer j kept h1 RT Tin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcEP.
Module QcEQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 QZ QU Qaa Qfk.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 Qa8 QbU Qbu QaC Qae Qaa Qat Qao Qb0 Qhv.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qb0 Qbu Qao QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD Qhv Q5B Qfk Qas Qaa Qa0 QaT.
Import Qfr Qg8 QdB Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QbU.
Import Qfr QdB QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qj5 Qg8 Qa6 QaZ Qbb Qgn.
Import QXJ Qg7 QHr QTe QlD QaQ QT QU QQ Qad Qh5 Qeg QJ QmM Qhl Qgv Qae Qj7 Qab Qh7 QZ Qau QaP QaC Qa8 Qcw Qat Q5B Qfk Qb0 Qbu Qhv Q8d Qkf Qao Qaa.
Import Parameters.
Import Qww Qb4E Q7O QcE0 QcDk QcE2 QcEO QcEP.
Open Scope N_scope.
  Theorem Yhja {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin O1648 Slot Fit QK T Kk V Run watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(destruct O1648 as[E|E];rewrite E;intros I;cbn in I;destruct I as[E2|[E2|[E2|[E2|[]]]]];discriminate E2).
assert(Off64:record_offset spec<=64)by(destruct O1648 as[E|E];rewrite E;lia).
pose proof(YhjY s tx spec dst RdS O1648 Slot)as Strong.
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvY s x y Hx Hy);lia).
pose proof(Yhiu s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrm s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(Yd3 s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcM key(record_key_size spec)x ->exists b len,(Kx b len \/mtrR b len) /\YC b len x).
{ intros x W0;destruct(QK x W0)as(b&len&Kb&C);exists b,len;split;[left;exact Kb|exact C]. }
destruct(YhjX s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/mtrR b len)spec dst key value ret M Lay Ix KR3 Sub Tin Mut Off64 Strong Slot Fit QK2 T Kk V Run)as(Lt& (Sct&Ixt) &RTt&Frm&High&WarmK&Mono&Exp).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof(w2n_lt h1)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite HLm,Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YC;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(Yhit t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[refine(YepQ s t bs tx msg fence first owns false spec dst key value ret RTs Tin _ Slot M T Kk V Run StS _)|refine(YhjZ s t bs tx msg fence first owns spec dst key value ret RTs Tin O1648 Slot M T Kk V Run RdS _ Exp)]].
2:{ cbn;destruct O1648 as[E|E];rewrite E;discriminate. }
2:{ unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YC;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YC;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(Yd3 t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(Yhiu s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbV s msg off ->YbV t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhip s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yl s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6I s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yl in*;rewrite(Mw off Off);exact Sw.
- exact(YeU s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(Yd3 t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
End QcEQ.
Module QcER.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ Qau QbO Qa8 Qat QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qat Qi7 Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw QbO Qa0 QdQ Qa8 Qbh QaC QaK Qae Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU Qeu Qel QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY QbO QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QQ Qbh.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qat QaK Qbs Qbi QaC Qao.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD QeG Qas QbO Qa0 Qbh QaT Qbl Qb2.
Import Qg8 Qel QdB Qau Qa8 Qbi Qat Qae QJ Qad Qab QQ QT QaP.
Import QaK QaC QcA QRX Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 Qit.
Import Qln.
Import QNh.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR QRX Qg8 Qel QbKt QcA QQw Qcy.
Import QbMu Qeu Qbb QaC Qbl Qbh QaK QeG Qbi QT QJ QQ Qae Qad Qab Qh7 Qhx QaX Qa0 Qat Qa8 QaT Qau QTe QdQ QbO QcDP QcDk.
Open Scope N_scope.
  Lemma Yhjb {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb(sz:N):YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhi5 X hp kb sz) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(YfuP X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yn1 t h0 dir parts records zones Dir b len P))).
Qed.
Lemma Yhjc {F}(t:state 64 F)bs tx msg owns X hp kb(sz:N):Yj5 t bs tx msg owns(Yhi5 X hp kb sz) ->Yj5 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YC in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhjd {F}(t:state 64 F)top X hp kb(sz:N):Y8p t top(Yhi5 X hp kb sz) ->Y8p t top X.
Proof.
intros C ix N R b len S;apply(YfuP X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcI t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhje {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(sz:N)(owns X:word 64->N->Prop):mapped s ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbI s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj5 s bs tx msg owns X ->Y8p s hp X -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbI t msg/\ Yj5 t bs tx msg owns X/\Y8p t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->w2n kb+sz<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YvY s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya9 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yuo s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhi5 X hp kb sz).
assert(RCY:YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YvY s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvv s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yn1 s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj5 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YvY s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YC;lia. }
assert(IxY:Y8p s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcI s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YC b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YC in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(Yfoj s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yhjb t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb sz RCt)|split;[exact Ixt|split]].
- exact(Yhjc t bs tx msg owns X hp kb sz Covt).
- exact(Yhjd t top X hp kb sz IxCt).
Qed.
Theorem Yhjf {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64)(sz:N):YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbI s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 ->w2n kb+sz<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbI t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YvY s h hp H0 H)as E;subst h.
destruct(Yhje s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb sz owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yyc s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydo s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YC in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcER.
Module QcES.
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
Import QZ.
Import alignment.
Import Qau Qbh Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QQ QT QJ QZ QaP Qb2 Qbi QaQ QaE Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import QaC QZ QT Qaa QaE Qit QQ Qab QaK Qat Qae Qad Qbi Qbh Qbl Qa0 QaQ Qln QBR Qfr QVG QeG Qlt Qg8.
Import QHr SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QaT QVG.
Import extra.
Import ffi.
Import QT QJ Qo3.
Import panSem.
Import QHr Qau Qa8 Qat QlD Qad Qae QZ QQ QJ Q6M QT.
Import lemmas.
Import Qae Qad QQ Qab Qau Qat Qi7 QZ Qfk Qbl Qaa.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT QZ Qhf QbY Qab Qau Qfw QaE Qa0 Qa8 Qbu Qbh QaC QaK Qae Qaa Qbi Qat Qao Qb0 Qhv.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8 QaE.
Import Qbs.
Import QBs Qb12 Qb14 Q8c Qc7 Qiz Qb2.
Import Qln.
Import Qfr QVG.
Import Q0d.
Import Qj5 Qgn.
Import QXJ.
Import Qlt QlD.
Import Qh5 Qeg QmM Qgv Qj7.
Import Q5B Q8d Qkf.
Import Qao Qa3 Qoa QaZ Qbu.
Import Qb0 ProtectedGlobal.
Import QLu QaM QIL Qg7 Q6M QcDL Qhv Qfk Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8.
Import Qbb QaC Qbl Qbh QaK QeG Qbi QaQ QT QJ QQ Qae Qad Qab Qaa QZ Qh7 Qhx QaX Qa0 Qat Qa8 QaT Qau QTe QHr.
Import QyC QO1 QQA QcB QbKQ QfG Qbs Qfv QSN.
Import Qb2 Qb3e Qbb Qkf.
Import QVG QnJ Q8c QbJ9.
Import QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QFg QEw Qkm QHP QbJn QDT QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr QaE Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B Qhv.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d QaK QaC Qau Qa0 QaT Qa8 Qbi Qb0 Qbu Qlt Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qad Qae Qbh Qaa QWM QcF Qb0j Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QZ Qit QcDL Qww Q7O QcEH QcER QcE0 QcE2 QcDk.
Open Scope N_scope.
  Lemma Yhjg {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)(sz:N)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb sz ->w2n bs+80<=w2n kb ->w2n kb+sz<=w2n tx ->Yn s hp ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YvY s h hp Ptr H)as E;subst h.
unfold YiJ in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcI s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
Theorem Yhjh {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(jl next cnt:word 64):mapped s ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true -> (forall hp,Yn s hp ->w2n hp<=w2n next/\w2n next<=w2n Yy/\YSV s t hp next jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm Al Grow watch J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Alh&Cap&Grp).
destruct(Grow hp H)as(Lo1&Hi1&Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n jl \/w2n jl+YP<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
assert(Read:forall h old fresh warm,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s h owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros h old fresh warm Hh Bl Tl Wl G0 a C;pose proof(YvY _ h hp Hh H)as Eh;subst h.
destruct(Yhjg s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)as(Hi&Hole).
exact(Band a Hi Hole). }
destruct(Yhjf s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp next jl YP Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>Yhjg s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Kc:forall c,watch c ->memory t c=memory s c).
{ intros c Wc.
pose proof Fr as(FLo&FHi&_);change(2952790016<=w2n child)in FLo;change(w2n child+280<=2965299200)in FHi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
destruct Wc as[->|[->|[->|[->| ->]]]].
1-3:apply Write;[right|];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
all:apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ exact(Yhi0 s t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp next KR(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n jl+YP<=w2n a)by(intros ax Wax;lia).
exact(Yvs s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YEq s t tx fence StS Dm TG);intros cS LoS HiS;apply Band;[lia|right;lia]|exact(YhjO s t bs tx msg fence first owns jl YP hp next RT OwnLog JHi ltac:(lia)RdS H Ht Lo1 Dm Bm Band)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RT9.
pose proof RT9 as(h9&_&_&_&H9&_&_&_&_&_&_&_&Gbs9&Gts9&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs9 in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts9 in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvY s x y Hx Hy);lia).
pose proof(Yhiu s s bs tx msg fence first fenceR firstR _ mtrR RT9 RM Mono0)as RMs.
pose proof(Yrm s bs tx msg fence first _ _ RT9 RMs)as KR2.
pose proof(Yhi0 s t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp next KR2(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm)as KR2t.
pose proof(Yd3 t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(YvY s x hp Hx H),(YvY t y next Hy Ht);exact(proj1 Span). }
pose proof(Yhiu s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YAq s bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydd s hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbV s msg off ->YbV t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhip s msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yl s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6I s msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yl in*;rewrite(Kc _ Wo);exact Sw.
- apply(YeU s t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybh,Y8 in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcES.
Module QcET.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr QdQ Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QsM Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa0 QdQ Qa8 QbC QbU QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QbC Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY QdQ Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import QxX Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM QaZ Qiz QlD Q5B QDq Qas Qaa Qa0 QbC QaT Qb2.
Import Qfr Qg8 QdB Qau Qa8 Qbi Qat Qae QJ QZ Qad Qab QQ QT QU QaP QsM QrE.
Import QaQ QaK QaC QcA QbU Qcw QYG Qqv Qlt Qln Qcy.
Import pan_commonProps.
Import Qfw Qit.
Import Qln QBR.
Import QdB Qa0.
Import QOE SiteTracker.
Import Q0d.
Import Qj5 Qbb Qgn.
Import QXJ.
Import QcD6 QbLH QbLL QdQ Qcy Qlt QUi Qb8p QcX QcA Qb2 Qfr Qas QbC Qqv Qg8 QYG QsM Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 QaT QbU.
Import QcDO QbKV QrE QHr QTe QlD QaQ QT QU QQ Qad Qh5 Qeg QJ QmM Qhl Qgv Qae Qj7 Qab Qh7 Qcw QZ Qa8 QaK Qau QaP Qbi QaC Qj9 Qat Q5B Q8d Qkf Qao Qaa.
Import QcDe Qww Qb4E Q7O QcDu QcE0 QcE2 QcDk.
Open Scope N_scope.
  Theorem Yhji {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->Yf1C s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybi s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Linked Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(record_key_size spec)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhi4 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Mut Linked Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &RCt&FrK).
destruct(YpX s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(YvY t top0 top Ht0 Ht)as E0;subst top0.
pose proof(Yed s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(Yfnm s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(Yd3 s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvY s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybq s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
pose proof(proj1 Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfpP s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvY s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YvY t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybq t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YC;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya9 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvY s h1 hp Hs1 H)as Ea;pose proof(YvY t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvY s h hp Hh2 H)as Eh;subst h.
destruct(Yhip s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya9 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcI s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
Theorem Yhjj {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 ->(record_offset spec<>16/\record_offset spec<>48) ->Yf1C s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin Mut Off64 Off32 N1648 Linked Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(Yhiv head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>Yhji s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin Mut Off64 Linked Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>YepQ s t bs tx msg fence first owns false spec dst key value ret R0 Tin Off32 Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhih s t bs tx msg fence first owns false spec dst key value ret R0 Tin N1648 Slot M T Kk V Run S0 P0)).
Qed.
End QcET.
Module QcEU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QZ QQ QJ Q6M QT.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Qau Qat Qi7 QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qac Qaj Qhf QbY Qab Qau Qfw QaE Qa0 Qa8 QbU QaC Qae Qaa Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import QkY.
Import Qit QSM Qaj QjN QCF QRz Qv8 QaE.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD Q5B Qas Qaa Qa0 QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qfw QaE Qit QkY.
Import Qln.
Import SiteTracker.
Import Q0d.
Import Qj5 Qgn.
Import QXJ.
Import Qb8p.
Import Qfr Qas Qa3 Qoa QaZ Qac.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 QbU.
Import QlD.
Import Qh5 Qeg QmM Qgv Qj7 Q5B Qao.
Import Q6M QcDL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS Qaj QdB QBR Qg8.
Import Qbb QaC QaQ QT QJ QQ Qae Qad Qab QU Qaa QZ Qh7 Qhx QaX Qa0 Qat Qcw Qa8 QaT Qau QTe QHr.
Import QyC QO1 QQA QbKQ QfG Qbs Qfv QSN.
Import Qb3e.
Import QnJ Q8c QbJ9.
Import QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QFg QEw Qkm QHP Qf2 QbJn QDT QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QpM QlD Qcw Q0d QaC Qau Qa0 QaT Qa8 Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ QF5 QxB QaMl Qdu QaQ Qj5 Qat Qfr Qg8 QWM QcF Qb0j Qhx.
Import ProtectedGlobal.
Import QaZ Qao QcDL QQ Qaj QT QU QZ QJ QaZd QaM QaX QaE QaP Qo3 Qrl Qae Qbb.
Import Qit QbL QcB Qac Qab QHR QbU Qaa Qad Qb8p QkY QbLe Qww Q7O QcEQ QcDl QcES QcET QcDk.
Open Scope N_scope.
  Theorem Yhjk {F}{ExtraR:word 64->N->Prop}(root:prog 64)(head start s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key val:word 64)ret(jl:word 64):mapped start ->reached root start(Yh guestFn_jset)s ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord jl) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 -> (record_offset spec<>16/\record_offset spec<>48 ->Yf1C s dst) ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->(forall x,YcM key(record_key_size spec)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Mst Reach Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG Tin Mut Off64 Off32 Linked Slot Fit QK T K V Run watch J(Js&KR).
pose proof(path_mapped _ _ _ _ Mst Reach)as Ms.
pose proof Js as((_& (Sc&_) &Tb&_) &_).
pose proof Tb as(hp&a0&b0&H&Al&Cap&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(YEG root start s t hp jl dst key val ret Ms H Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Log CapG T K V Reach Run)as(en&fin&rv&next&cnt&AtH&EvalH&End&_&Ten&Ken&Ven&AlN&Span&_&G&Dm&Bm&Write).
assert(Grow:forall h,Yn s h ->w2n h<=w2n next/\w2n next<=w2n Yy/\YSV s en h next jl).
{ intros h Hh;rewrite(YvY _ h hp Hh H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
destruct(Yhjh head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR jl next _ Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm AlN Grow(conj Js KR))as(Jen&KRen).
assert(Ht:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(SlotEn:Yl en tx(record_offset spec)=Word dst).
{ unfold Yl in*;rewrite Write;[exact Slot| |];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ Mst AtH)as Men.
assert(Leaf:J fin/\Y7 fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ assert(Dec:(record_offset spec=16 \/record_offset spec=48) \/(record_offset spec<>16/\record_offset spec<>48)).
{ destruct(N.eq_dec(record_offset spec)16)as[E|N1];[left;left;exact E|].
destruct(N.eq_dec(record_offset spec)48)as[E|N2];[left;right;exact E|right;exact(conj N1 N2)]. }
destruct Dec as[O1648|N1648].
- exact(Yhja head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin O1648 SlotEn Fit QK Ten Ken Ven EvalH Jen).
- pose proof(Yfqk s en bs tx msg fence first owns hp next spec dst jl RT H Ht(proj1 Span)OwnLog Tin Slot(Linked N1648)Dm Bm(fun a Hi Away=>Write a(or_introl Hi)Away))as LinkedEn.
exact(Yhjj head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin Mut Off64 Off32 N1648 LinkedEn SlotEn Fit QK Ten Ken Ven EvalH Jen). }
destruct Leaf as(Jf&KRf).
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))End).
exact(YhiW head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(YI _ _ _ _ EvalH Men)Pre Ord EqX(f_equal memaddrs End)(f_equal be End)(conj Jf KRf)).
Qed.
End QcEU.
Module QcEV.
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
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QT QJ QaP QaQ QaE Qit QdB QbC QcB Qac Qab QIq QHR Qww QbU.
Import panLang.
Import Q5S QE7 Q1F Qaj Qbs QbLf QNX Qdv.
Import extra.
Import ffi.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU QQ QJ Q6M QT.
Import lemmas.
Import QQ Qaj Qab Qau Qat Qi7.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QU Qac Qaj Qhf QbY Qab Qau Qfw QaE Qa0 Qa8 QbC QbU QaC Qat Qao.
Import asm.
Import Qko QkC.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ.
Import QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 Qiz.
Import QaE Qit.
Import Qln.
Import SiteTracker.
Import Q0d.
Import Qj5 Qgn.
Import QXJ.
Import Qfr Qas Qa3 Qoa Qac.
Import ProtectedGlobal.
Import QLu QaM QIL Qg7 QbU.
Import QlD.
Import Qh5 Qeg QmM Qgv Qj7 Q5B Qao.
Import Q6M QcDL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS Qaj QdB QBR Qg8.
Import Qbb QaC QbC QaQ QT QJ QQ Qab QU Qh7 Qhx QaX Qa0 Qat Qcw Qa8 QaT Qau QTe QHr.
Import QyC QO1 QQA QcB QbKQ QfG Qbs Qfv QSN.
Import Qb3e.
Import QnJ Q8c QbJ9.
Import QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QFg QEw Qkm QHP QbJn QDT QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QbC QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QpM QlD Qcw Q0d QaC Qau Qa0 QaT Qa8 QbU Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ QF5 QxB QaMl Qdu QaQ Qj5 Qat Qfr Qg8 Qac QWM QcF Qb0j Qhx.
Import ProtectedGlobal.
Import Qao QcDL QQ Qaj QT QU QJ Qab QaM QaX QaE QaP Qo3 Qrl Qbb.
Import Qit QbL Qdv QbLe Q0K QNX Qww Q1F Q7O QcDl QcEU.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
  Theorem Yhjl {F}{ExtraR:word 64->N->Prop}(head en t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)key ret(jl:word 64):mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->YbF en jl ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in let Q:=fun u0:state 64 F=>J u0/\Y7 u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(commit,en)=(Some(panSem.Return ret),t) ->Q en ->Q t.
Proof.
intros Map Key Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(Jn&Cap)Fit QK watch J Q Run Qen.
pose proof(proj1 Map)as Code.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(YhiW head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(P:=fun u0:state 64 F=>mapped u0 ->Q u0).
refine(Y13 en t P ret Map Run _ _ _(fun _=>Qen)(YI _ _ _ _ Run Map)).
- intros s z E Ps Mz.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact Mz).
exact(Same0 s z Ms(f_equal(fun x=>(memory x,globals x))E)(f_equal memaddrs E)(f_equal be E)(Ps Ms)).
- intros s z Ms Data Dom Byte Ps _;exact(Same0 s z Ms Data Dom Byte(Ps Ms)).
- intros b u v value Kind At Eval Pu _.
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Pu Mu)as Qu.
destruct Kind as[->| ->];[|pose proof(path_mapped _ _ _ _ Map At)as MuC;pose proof Qu as(((_&_&_&_) &_&StU&_) &_);destruct(evaluate_invariants _ _ _ _ Eval)as(DmU&_&BmU&_);exact(Same0 u v MuC(YRv u v value MuC(Yemk u tx fence StU)Eval)DmU BmU Qu)].
pose proof Qu as(((_& (Sc&_) &_&_) &_) &_).
pose proof(proj1 Sc)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzq en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(YyM en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(YnC en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbF u jl).
{ split;rewrite Bind;first[exact Jn|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct Names as(Log&CapG).
exact(Yhjk commit head en u v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR YZv tab key val value jl Map At Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows,YZv;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(unfold YZv;cbn;lia)ltac:(unfold YZv;cbn;discriminate) (fun N=>False_rect _(proj1 N eq_refl))Slot Fit QK Tab Ku Value Eval Qu).
Qed.
End QcEV.
Module QcEW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qae Qaa Qad QaM Qab QJ QQ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QPL QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qb0 Qa8 Qao Qbu.
Import panSem.
Import QHr Qau Qa8 QlD Qad Qae QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qab QJ Qau Qi7 Qbu Qae Qaa Qao Qb0.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qb0 Qbu Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qau Qa8 Qae QJ Qad Qab QQ QT QaP.
Import QaQ Qlt Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import Qlt Qb0 Qbu QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import QPL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B QVG Qh7 Qhx.
Import QaT.
Import QbMw QTe QxB QnJ Q8c QHr QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Qdu QpM QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC QTe QHr Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B.
Import QrD QeL SiteTracker.
Import QaM QpM QlD Q0d Qau QaT Qa8 QbMw Qb0 Qbu Qlt Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ QF5 QxB QaMl QPL QQ Qdu QaQ Qj5 Qfr Qg8 Qad Qae Qaa QWM QcF Qb0j Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao QbN2.
Import QcDd Qww Q7O QcDf QcDk.
Open Scope N_scope.
  Theorem Yhjm {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof Keep as Band.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(YhiJ _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYD _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAq _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYD _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Wb:forall a:word 64,w2n written<=w2n a ->w2n bs<=w2n a)by(intros ax Wax;lia).
exact(Yvs _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a(Wb a Wa)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEq _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YhiL _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvY _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfuf _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfug _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybh,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEW.
Module QcEX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qaa QaM QQ Qac Qab QJ Qae Qbs Qad.
Import Parameters.
Import Base Classical.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas QfG Qbs Qae Qaa Qad QaM Qab Qaj QJ QQ QT Qac QaH Qfv QU ProtectedGlobal.
Import Qhx QcX QSN QPL QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QU Qac Qaj Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qa8 QcX Qj9 Qao.
Import panSem.
Import QHr Qau Qa8 QlD QU Qad Qae QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 QU Qae Qaa Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import QT QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qmi Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QcX QEU QdB QDH QGh Qj9 QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qae QJ Qad Qab QQ QT QU QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import Qb3e.
Import Qarr.
Import QatS QBR.
Import QnJ Q8c QbJ9.
Import QIJ Qb1c Qo7 Qb1f Qb1Y QFg QEw Qkm QHP QbJn QDT QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpM Q0d Qzk Qex QvO Qa3.
Import QhQ QF5 QxB QaMl QPL Qdu Qfr QWM QcF Qb0j Qhx.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq QaX Qcu.
Import ProtectedGlobal.
Import Qrl Qo3.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB Qas Qaa Qab QU QaP QqP Qb2s.
Import Qaj Qac QbL Qbb Qg7.
Import Qa8 Qau QaT QQ Qae Qad QcX QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import QcX Qj9 Qg7.
Import QAz.
Import QQf.
Import QaQ Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qa6 Qaa QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qbq.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU Qaa Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import Qaj QaX Qhf QbY Qfw Qa8 QcX Qj9 QQf QAz Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QaM QbZ QSV.
Import QbM Qbq QaT Qau Qg7 QSK Qbb Q5B QlD QT QJ QQ Qao Qbs Qab QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDS Qbs Qww Q7O QcEW QcDl QcDk.
Open Scope N_scope.
  Theorem Yhjn {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in let Q:=fun u:state 64 F=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_get_account)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),last) ->Q last) -> (forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_modify_state_commit)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return v),last) ->Q last) ->Q s ->Q t.
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr Run watch J Q Getter Commit Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(YhiW head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(R:=fun u:state 64 F=>mapped u ->Q u).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
exact(Same0 u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)(Ru Mu)). }
refine(YhiA s t ret R R Ms(fun _=>Qs)Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Ev Ml;exact(Getter en last v At Inh(Ren(path_mapped _ _ _ _ Ms At))Ev).
- intros pre At Rpre;pose proof(Rpre(path_mapped _ _ _ _ Ms At))as(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_).
exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top At Rx Fm Nm High My.
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(Rx Mx)as(Jx&KRx).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YvY _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(Yhjm head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx).
- intros en last v At Inh Ren Ev Ml;exact(Commit en last v At Inh(Ren(path_mapped _ _ _ _ Ms At))Ev).
Qed.
End QcEX.
Module QcEY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QJ QG QQ QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan QSN QWM QbU Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qai.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj Qhf Qan QbY Qab Qau Qfw QaE.
Import Qbs QbU QaC Qa8 Qcw Qaq QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QQ QJ QaU Qod Q6M Qav QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC Qav.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfO SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qav.
Import Classical.
Import QJ Qaq QU Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow Qav QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qv8 QaE.
Import ffi.
Import QBs Qav Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ Qad QY Qab QQ QG QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw QaE Qit.
Import Qln.
Import Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qaq QY Qad Qac SiteTracker Qcf QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Qav QG Qan Qah Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M Qod QkC QaE Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpM QbJd Q0d QbU Qcf Qzk Qex QvO Qa3.
Import QhQ Qdg QF5 QxB QaMl Qdu Qfr QWM QcF Qb0j Qhx QfO.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu.
Import ProtectedGlobal.
Import Qrl Qo3 QaU.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB QY Qas Qab QU QaP QqP Qcw Qb2s.
Import Qaj Qac QbL Qbb Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qat QT Qa7 QcY QJ QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU Qadp.
Import Qg7.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao Qat Qa6 QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq Qai.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QfO QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qaq Qtb QbL QBF Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Q9i Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Q9i Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ QaU Qdu Qdg Qjz QAt QjT Qc7.
Import ProtectedGlobal Qav Qa7.
Import Qaj QaX Qhf QbY Qfw QaE Qa8 Qcw QcY Qa3 Qoa QLu.
Import Qaq QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qah Qod Qa6 Qan Qai QaM QbZ QSV.
Import QbM Qbq QaC QaT Qau Qat QbU Qg7 QSK Qbb Q5B QlD QG QT QJ QY QQ Qao Qbs Qab QU Qac Qad.
Import Parameters.
Import Qbs Qbb.
Import QGD ProtectedGlobal.
Import Qod Q6M.
Import SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ Qav QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv Qaq QJ QY QaU QG Qad QbKO.
Import Q7L QaT Qat.
Import Qaq ProtectedGlobal.
Import Qgv QcB QHR Qww Qbs Qfr QaQ QaC Qas QbU Qac Qg8.
Import Qhx Q6M QcDL QQ QaM QaX QaE Qo3 Qrl.
Import Qit QbL Qdv QxB QpM QG QkC QcF QY QbJd.
Import QT QU Qao Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfO QaU Qad SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import Qod QaU Q6M Qaq QxB Qav Qan QG Qe9 QiP Qai Qc7 QT QU QaM QQ Qac Qab QJ QY Qad Qbs QbLc QcDR Qww Q7O QcEN QcEV QcEX.
Open Scope N_scope.
  Lemma Yhjo {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8K Yfqi(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem Yhjp {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth Yi7 hs ->reached YeH st Yi7 hs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi7 hs p u ->YbF u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in forall q xs u b ls rt o t,lreach Yi7 hs q u ->YN q(strlit "increment_nonce")xs ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(YbD _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(Yhjo call t o Mc Ev Fin)as[ret ->].
pose proof(Yhi8 hs u q _ xs _ ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
refine(Yhjn head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR ret Mc Pre Ord BsA ArrF BsW Fr Ev _ _ Live).
- intros x y v Rx Inh Qx Evx.
exact(YhjW(Yh guestFn_increment_nonce)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH(Inh key Addr)Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rx Evx Qx).
- intros x y v Rx Inh Qx Evx.
pose proof(reached_trans _ _ _ _ _ _ Inside Rx)as Rvx.
pose proof(path_mapped _ _ _ _ Mc Rx)as Mx.
refine(Yhjl head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx(Inh key Addr)Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK Evx Qx).
Qed.
End QcEY.
Module QcEZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas Qat QfG Qbs Qae Qaa Qad QaM Qab QJ QQ QT QaH Qfv QU ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw.
Import Qbs Qaa Qa8 Qcw Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qab QJ Qau Qi7 QU Qae Qaa Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qcr Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qcr Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qat Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 Qcr QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qau Qa8 Qat Qae QJ Qad Qab QQ QT QU QaP.
Import QaQ Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qfr Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qad SiteTracker Qae Qaa QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Qcr Qdu QpM QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpM Q0d Qzk Qex QvO Qa3.
Import QhQ QF5 QxB QaMl Qdu Qfr QWM QcF Qb0j Qhx.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq QaX Qcu.
Import ProtectedGlobal.
Import Qrl Qcr QJi Qo3.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB Qas Qaa Qab QU QaP QqP Qcw Qb2s.
Import QbL Qbb Qg7.
Import Qa8 Qau QaT QQ Qae Qad Qat QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import QaQ Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qcr Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat Qa6 Qaa QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU Qaa Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import QaX Qhf QbY Qfw Qa8 Qcw Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import Qab Qae.
Import Qa6 QT QaM QbZ QQ QSV QJ.
Import QbM Qbq Qad QaT Qau Qat Qg7 QSK Qbb Q5B Qbj7 Q69 QlD Qww Q7O QcEW QcDk.
Open Scope N_scope.
  Theorem Yhjq {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->exists en fin,reached(Yh guestFn_set_code)s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin/\ J en/\Y7 en bs tx msg fence first(fun b len=>(owns b len \/Kx b len) \/(b=hp/\len=32)) /\ (forall x,YcM hp 32 x ->YC hp 32 x).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run watch J(Js&KR).
pose proof Js as((_&_&Tb&_) &_).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YvY _ hq hp Hq H)as E;subst hq.
destruct(YfrA s t hp clen st pad frontier ret Ms H Cap Clen KS Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&Names&Dm&Bm&Keep&Eu&Back).
assert(Ate:aligned 3(Yab hp(n2w 32))=true)by exact(Ymf _ _).
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Lo Hi;apply Keep;[lia|left;exact Hi]).
pose proof KR as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YvY _ h1 hp H1 H)as E1;subst h1.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory en(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
apply Keep;rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);[lia|right;lia]. }
assert(Grow:forall h,Yn s h ->exists top,Yn en top/\aligned 3 top=true/\w2n h<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory en a=memory s a).
{ intros h Hh0;rewrite(YvY _ h hp Hh0 H);exists(Yab hp(n2w 32)).
split;[exact Top|split;[exact Ate|split;[lia|split;[exact(proj2 Span)|exact Band]]]]. }
destruct(Yhjm head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KR Js)as(Je&_).
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split;[exact Je|split]]]]]]].
- exact(Ygpm s en bs tx msg fence first hp(Yab hp(n2w 32))_ 32 ltac:(lia)KR(or_introl Pre)H Top Ate ltac:(lia)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QcEZ.
Module QcEa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 Qas Qat QfG Qbs Qae QZ Qaa Qad QaM Qab Qaj QJ QQ QT Qac QaH Qfv QU ProtectedGlobal.
Import Qhx QSN QPL QWM Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa.
Import lemmas.
Import QU Qac Qaj Qhf QbY Qab Qau Qfw.
Import Qbs QZ Qaa Qa8 Qcw Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QZ QQ QJ Q6M QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qi7 QZ QU Qae Qaa Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qcr Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qcr Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qaa Qas Qg7.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qae Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 Qcr QaM Qiz QlD Q5B Qas Qaa QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ Qcw Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qfr Qj5 QcF Qb0j Qb3e Qkf QaM.
Import ProtectedGlobal.
Import QPL Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ Qad Qac SiteTracker Qae Qaa QU QZ.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 Qcr Qdu QpM Qaj QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpM Q0d Qzk Qex QvO Qa3.
Import QhQ QF5 QxB QaMl QPL Qdu Qfr QWM QcF Qb0j Qhx.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq QaX Qcu.
Import ProtectedGlobal.
Import Qrl Qcr QJi Qo3.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qkf Qao.
Import QdB Qas Qaa QZ Qab QU QaP QqP Qcw Qb2s.
Import Qaj Qac QbL Qbb Qg7.
Import Qa8 Qau QaT QQ Qae Qad Qat QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import QaQ Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qcr Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat QZ Qa6 Qaa QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU Qaa QZ Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz Qkf.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import Qaj QaX Qhf QbY Qfw Qa8 Qcw Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QaM QbZ QSV.
Import QbM Qbq QaT Qau Qat Qg7 QSK Qbb Q5B QlD QT QJ QQ Qao QJi Qbs Qab QZ QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDN Qbs Qww Q7O QcEZ QcEW QcDl QcDk.
Open Scope N_scope.
  Theorem Yhjr {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen ptr st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Ya s(strlit "code")ptr ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in let Q2:=fun u:state 64 F=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/(Kx b len \/(b=hp/\len=32)))in(forall en x y v tab desc,reached(Yh guestFn_set_code)s Yjj en ->reached Yjj en(Yh guestFn_jset)x -> (forall q,YcM hp 32 q ->YC hp 32 q) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->Q2 x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q2 y) -> (forall en b x y v,reached(Yh guestFn_set_code)s Yjj en ->(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached Yjj en b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q2 x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q2 y) ->J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen Code KS Run watch J Q2 Publish Account Ps.
destruct(Yhjq head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen st pad frontier ret Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run Ps)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&KRen&Words).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q2 x ->Q2 y).
{ intros x y Mx Eq Dm Bm;exact(YhiW head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Q2en:Q2 en).
{ split;[exact Jen|].
refine(Yd3 en bs tx msg fence first _ _ _ KRen).
intros b0 len0[O|[Kb|Hb]];[left;left;exact O|left;right;exact Kb|right;exact Hb]. }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2(proj1 Jen)))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(Q2fin:Q2 fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
refine(Yhi3 en Q2 tx ptr clen hp Men _ _ _(fun x y v tab desc R T K V S Qx E=>Publish en x y v tab desc Visit R Words T K V S Qx E) (fun b x y v Kind R Inh Qx E=>Account en b x y v Visit Kind R(fun key K=>Inh key(AddrEn key K))Qx E)fin ret Ts Hh CodeEn Hc Eu Q2en).
- intros x y My E Qx.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
exact(Same0 x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Qx).
- intros x(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm Nm High(Jx&KRx).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YvY _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(Yhjm head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx). }
pose proof(YI _ _ _ _ Eu Men)as Mf.
destruct(Same0 fin t Mf(f_equal(fun z=>(memory z,globals z))Back)(f_equal memaddrs Back)(f_equal be Back)Q2fin)as(Jt&KRt).
split;[exact Jt|].
refine(Yd3 t bs tx msg fence first _ _ _ KRt).
intros b0 len0[O|Kb];[left;exact O|right;left;exact Kb].
Qed.
End QcEa.
Module QcEb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qaw Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qad QaM Qdg QY Qab Qaj QJ QG QQ QN QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan QSN QWM QbU Qao QxB QlD QHr QF5 QTe.
Import alignment.
Import Qai.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac Qaj Qhf Qan QbY Qab Qau Qfw QaE Qa0.
Import Qbs QbU QaC Qa8 Qcw Qaq QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad QQ QJ QaU Qod Q6M Qav QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau Qi7 QU QaC Qat Qao.
Import asm.
Import Qko QkC Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfO SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 QaT Qau Qcw QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qav.
Import Classical.
Import QJ Qaq QU Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow Qav QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT Qa0 QjN QCF QRz Qat Qau Qv8 QaE.
Import ffi.
Import QBs Qav Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas Qa0 QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat QJ Qad QY Qab QQ QG QN QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw QaE Qit.
Import Qln.
Import Q0d.
Import Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qbb QaC QaQ Q5B Qh7 Qhx Qa0 Qcw.
Import QaT.
Import QTe QxB QnJ Q8c Qaw QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 Qav QG Qan Qah Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M Qod QkC QaE Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpM QbJd Q0d QbU Qzk Qex QvO Qa3.
Import QhQ Qdg QF5 QxB QaMl Qdu Qfr QWM QcF Qb0j Qhx QfO.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu.
Import ProtectedGlobal.
Import Qrl QJi Qo3 QaU.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB QY Qas Qab QU QaP QqP Qcw Qb2s.
Import Qaj Qac QbL Qbb Qg7.
Import Qa8 QaC Qau QaT Qa0 Qaw Qan Qah QQ Qai Qaq Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU Qadp.
Import Qg7.
Import QaQ QaC Qa0 Qau Qa8.
Import QaT Qa7 QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao Qat Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import Qa0 QaC QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq Qai.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QfO QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qaq Qtb QbL QBF Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import QAt.
Import Qaw Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ QaU Qdu Qdg Qjz QAt QjT Qc7.
Import ProtectedGlobal Qav Qa7.
Import Qaj QaX Qhf QbY Qfw QaE Qa8 Qcw QcY Qa3 Qoa QLu.
Import Qaq QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI Qaw.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa0.
Import Qah Qod Qa6 Qan Qai QaM QbZ QSV.
Import QbM Qbq QaC QaT Qau Qat QbU Qg7 QSK Qbb Q5B QlD QG QT QN QJ QY QQ Qao QJi Qbs Qab QU Qac Qad.
Import Parameters.
Import Qbs Qbb.
Import QGD ProtectedGlobal.
Import Qod Q6M.
Import SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ Qav QT QU QkC QaMl Qaw Qah QaP QQ QWM QcY Qai Qaqw Qgv Qaq QJ QY QN QaU QG Qad QbKO.
Import Q7L QaT Qa0 Qat.
Import Qaq ProtectedGlobal.
Import Qgv QcB QHR Qww Qbs Qfr QaQ QaC Qas QbU Qac Qg8.
Import Qhx Q6M QcDL QQ QaM QaX QaE Qo3 Qrl.
Import Qit QbL Qdv QxB QpM QG QkC QcF QY QbJd.
Import QT QN QU Qao Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfO QaU Qad SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import Qod QaU Qbs Q6M QJi Qaq QxB QU QT QN QJ Qav Qad Qan QG QY QQ Qaw Qe9 QiP Qai Qc7 QcDR QbLy QbEm Q3d Qww Q7O QcEN QcEV QcDl QcEU QcEa.
Open Scope N_scope.
  Lemma Yhjs {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_set_code,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_set_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8K code_member(proj1 code_avoids_evm)(Yh guestFn_set_code)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem Yhjt {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs edel depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth Yi7 hs ->reached YeH st Yi7 hs ->panSem.code edel=Yi ->reached YcA edel Yi7 hs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi7 hs p u ->YbF u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in forall q xs u b ls rt o t,lreach Yi7 hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(YbD _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
destruct(YfVL edel u q xs b ls rt Cdel(reached_trans _ _ _ _ _ _ Rdel Ru)Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(Yhjs call t o Mc Ev Fin)as[ret ->].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Yhi8 hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
pose proof Live as(((_&_& (hp&a0&b0&H&Al&Cap&_) &_) &_) &_).
pose proof(YfrE start call M(Yac _ _ _ D)RcallS)as KS.
assert(QK2:forall x,YcM key 20 x ->exists b len,(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))b len/\YC b len x).
{ intros x W0;destruct(QK x W0)as(b1&len1&Kb&C);exists b1,len1;split;[left;exact Kb|exact C]. }
refine(Yhjr head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen ptr Yc1 Yc0 YG ret Mc Pre Ord BsA ArrF BsW Fr FrB H Hlen Hcode KS Ev _ _ Live).
- intros en x y v tab desc Vis Rj Words T K V S Q2x Evj.
pose proof(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ Vis Rj))as Rvx.
destruct(JNames _ _ Rvx)as(Log&CapG).
pose proof Q2x as(_&KR2).
pose proof KR2 as(hx&_&_&_&_&_&Limx&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
destruct(Bnd hp 32(or_intror(or_intror(conj eq_refl eq_refl))))as(_&_&Hb).
assert(FitH:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
exact(Yhjk Yjj head en x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 48 32 32 8)tab hp desc v jl(path_mapped _ _ _ _ Mc Vis)Rj Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(cbn;lia)ltac:(cbn;discriminate) (fun N=>False_rect _(proj2 N eq_refl))S FitH(fun q0 W0=>ex_intro _ hp(ex_intro _ 32(conj(or_intror(conj eq_refl eq_refl))(Words q0 W0))))T K V Evj Q2x).
- intros en b1 x y v Vis Kind Rb Inh Q2x Evb.
pose proof(Inh key Addr)as Ax.
pose proof(reached_trans _ _ _ _ _ _ Vis Rb)as Rcx.
pose proof(path_mapped _ _ _ _ Mc Rcx)as Mx.
destruct Kind as[-> | ->].
+exact(YhjW(Yh guestFn_set_code)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH Ax Fit QK2 Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rcx Evb Q2x).
+pose proof(reached_trans _ _ _ _ _ _ Inside Rcx)as Rvx.
assert(Same0:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 -> (J x0/\Y7 x0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))) ->J y0/\Y7 y0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))).
{ intros x0 y0 Mx0 Eq Dm Bm;exact(YhiW head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx0 Pre Ord Eq Dm Bm). }
refine(Yhjl head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx Ax Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK2 Evb Q2x).
Qed.
End QcEb.
Module QcEc.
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
Import QZ.
Import alignment.
Import Qau Qfw Qae QaK QaC QaT Qa8 QU QY QQ QT QJ QZ QaP QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import QaC QZ QT QU Qit QQ Qac Qab QaK Qae Qad QaQ Qln QBR Qfr QVG Qg8.
Import QHr Qaq SiteTracker QUN Qyk QaU QG ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe QaT QVG.
Import extra.
Import ffi.
Import QT QY QJ Qo3.
Import panSem.
Import QHr Qau Qa8 QlD QU Qad Qae QZ QQ QJ QaU Q6M QT.
Import lemmas.
Import Qae Qad QQ Qab Qau Qi7 QZ Qfk.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import QaT QG QZ QU Qac Qhf QbY Qab Qau Qfw Qa8 Qbu QaC QaK Qae Qao Qb0 Qhv.
Import asm.
Import Qko QkC.
Import alist.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Quw PlacedSites.
Import Qxh Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas.
Import SiteTracker.
Import QDM.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb15 Qb14 Q8c Qc7 Qiz Qawe.
Import Qb48 Q8b Qb4h Qb4i.
Import Qb4j Qln.
Import Qfr QdB QVG Q0d.
Import Qj5 QfQ Qg8 Qbb Qgn.
Import QXJ.
Import QUi QHr QTe QlD QaQ QWO Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaK QaP.
Import Q5B Q8d Qkf.
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QaZ Qac Qbu QG.
Import Qb0 ProtectedGlobal Qa8.
Import Qab QLu QaM QIL Qaq Qad Qg7 QaC QaT Qau Qhx Qae Q6M QJ QaU QY QcDL QcD9 QrE Qyk Qhv Qfk QcD7 QcDa Qww Q7O.
Open Scope N_scope.
  Theorem Yhju {F}(hw head u t:state 64 F)ls(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0(fun b len=>b=key0/\len=24) /\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u0 msg) /\ YiY u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yvb u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc7 u0 tx in J(set_locals ls(dec_clock u)) /\Y7(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 FW watch Outside J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
set(entry:=set_locals ls(dec_clock u))in*.
destruct(YhiF head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcO9 _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpX _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
assert(Kc:forall c,watch c ->memory t c=memory entry c)by(intros c Wc;exact(Kept c(Outside c Wc))).
split.
2:{ exact(Yhi0 entry t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp stop KR(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact Tbt|]]]|].
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YEq entry t tx fence StS Dm TG);intros cS LoS HiS;apply Kept;left;lia|exact(YhiH head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args _ rt _ initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)RdS)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 entry bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn entry x ->Yn entry y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YmI entry x y Hx Hy);lia).
pose proof(Yhhe entry entry bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrm entry bs tx msg fence first _ _ RTs RMs)as KR2.
pose proof(Yhi0 entry t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp stop KR2(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm)as KR2t.
pose proof(Yd3 t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn entry h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(YmI entry x hp Hx H),(YmI t y stop Hy Ht);exact(proj1 Span). }
pose proof(Yhhe entry t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YAq entry bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydd entry hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbV entry msg off ->YbV t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhhb entry msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yl entry msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6I entry msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yl in*;rewrite(Kc _ Wo);exact Sw.
- apply(YeU entry t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybh,Y8 in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcEc.
Module QcEd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY QN QT Qbn QaU QcF QxB QUN.
Import SourceSemantics Parameters.
Import QHr QbJC Qfr Qg8 QlD Qae Qad.
Import QpM SiteTracker QTe.
Import Q5B Qbb Qas Qao QcCw.
Import list.
Import pan_commonProps.
Import Qay Qan.
Import alignment.
Import Qau Qat Qfw Qae QaC QaT Qa8 QU QY QQ QN QT QJ QaP QaQ QaE Qit QdB Qas.
Import Base.
Import words alignment.
Import QaC QT QU QaE Qit QQ Qac Qab QN Qat Qae Qad QaQ Qln QBR Qfr QbU Qg8.
Import QHr Qaq SiteTracker QUN QaU Qcw QG ProtectedGlobal QlD QJ Qa8 Qau.
Import QTe QaT.
Import extra.
Import ffi.
Import QT QN QY QJ Qo3.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QQ QJ QaU Q6M QN QT.
Import lemmas.
Import Qae Qad QQ Qaj Qab Qau Qat Qi7 Qay Qai.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qac Qaj Qhf Qan QbY Qab Qay Qau Qfw QaE Qa8 QbU QaC Qae Qat Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QN QU QaP Qao.
Import QaG Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas Qay QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qey Qj0.
Import Qae Qeg.
Import Classical.
Import QbL Qo3.
Import QDD Qow QL7 QCO.
Import Qw5 Qmx FirstDirectRows.
Import Qa7.
Import Qit QSM QjN QCF QRz Qv8 QaE.
Import QBs Qb12 Qb15 Qb14 Qb1J Qiz.
Import Qln.
Import Q0d.
Import Qgn.
Import QXJ.
Import Qh5 QmM Qgv Qj7.
Import QcY.
Import Qa3 Qoa.
Import QLu QIL Qg7 Q6M QcDL Qa6 Qmk Qhl.
Import Qarr.
Import QatS QdB QBR QaP Qrl.
Import QrD QkC QcCw QbJd.
Import QcDM QyC QO1 QQA QcB QbKQ QaC Qas QfG Qbs QaH Qfv Qai Qay QSN QUN.
Import QaG Qdg QWM Qfr Qg8 QaQ Qj5 QcF Qb0j Qb3e Qbb QbU QaM.
Import ProtectedGlobal.
Import Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c Qaw QHr QlD Qau Qat Qa8 QbJ9 QbJC Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qey Qc7 QG Qan Qah Qdu QpM Qaj QaU Qbn QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M QkC.
Import QTe QHr QaE SiteTracker Qc7.
Import Qey.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q5B Q0d QbU Qzk Qex QvO Qa6 Qa3.
Import QhQ Qdg QF5 QxB QaMl Qdu QaQ Qj5 Qfr Qg8 QWM QcF Qb0j Qbn Qhx QaU.
Import QlD QfG QaG QaH Qa4 QaR.
Import Qao FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Import Qrl QdB QY Qas Qab QU QaP QqP Qcw Qb2s.
Import Qaj Qac QbL Qbb Qay Qg7.
Import Qa8 QaC Qau QaT Qaw Qan Qah QQ Qai Qaq Qae Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qat Qbq Qai.
Import QwY Qje QiS Qjz.
Import Qos.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qaq Qtb QbL QBF Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qbn Qa9F QE6 Qa3D Qaj.
Import QAt.
Import Qaw Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qa6 QaG Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import QhQ QaU Qdu Qbn Qdg Qjz QAt QjT Qc7.
Import ProtectedGlobal Qa7.
Import Qaj QaX Qhf QbY Qfw QaE Qa8 Qcw QcY Qa3 Qoa QLu.
Import Qaq QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI Qaw.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qah Qa6 Qan Qai QaM QbZ QSV.
Import QbM Qbq QbA6 Qos QaC QaT Qau Qat QbU QaG Qay Qg7 QSK Qbb Q5B QlD QG QT QN QJ QY QQ Qao Qbs Qab QU Qac Qad Qae.
Import Parameters.
Import Qbs Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ QT QU QkC QaMl Qaw Qah QaP QQ QWM QcY Qai Qaqw Qgv Qaq QJ QY QN Qae QaU QG Qad QbKO.
Import Q7L QaT Qat.
Import Qhx.
Import Qaq Qbn ProtectedGlobal QcF.
Import Qgv QcB QHR Qww Qbs Qfr QaQ QaC Qas QbU Qac Qg8 QcDL QQ QG QY QaM QaX QaE Qo3 Qrl Qae.
Import Qit QbL Qdv.
Import QT QN QU Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU Qad SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import QaU Q6M Qaq QxB Qan QG Qaw Qe9 QiP Qai Qc7 QT QU QaM QQ Qac Qab QJ QY Qae Qad QN Qbs.
Import QbJC QcDM QbJd Qey QcDW Qww Q7O QcEJ QcDl QcEL QcEM QcEY QcEb QcEc.
Open Scope N_scope.
  Lemma Yhjv f:YKw f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YKw,YfjJ in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Theorem Yhjw input ctxt s0 k(head hs edel head0 depth after last:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl initial:word 64)(lower:N)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth Yi7 hs ->reached YeH st Yi7 hs ->reached QG.entry_call start YeH st ->panSem.code edel=Yi ->reached YcA edel Yi7 hs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcM key 20 x ->exists b len,Kx b len/\YC b len x) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi7 hs p u ->YbF u jl) -> (forall p u,reached Yi7 hs p u ->YF u child) ->reached QG.entry_call start YgP head0 ->Ya head0(strlit "written")written ->Ya head0(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->lreach YgP head0 Yi7 hs ->Yn head0 initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun b len=>b=key/\len=24) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in let Q:=fun u:state 64 HostMemory.HostMemory=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(Yi7,hs)=(r,last) ->YaZ r ->lower<=clock last ->Q hs ->Q last.
Proof.
intros D start AtD Eqd Lay RDh Rsth Visit Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB KeysB OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JW JNames ActiveAll Global0 W S Dist FWb LexBody Init InitCap watch Outside J Q Run Flow Cut Qhs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RDh)as RvS.
pose proof(path_mapped _ _ _ _ M RvS)as Mh.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(YhiW head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Writer:forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t).
{ intros q f xs u b ls rt o t Wf Lex Here Enter call Ev Fin Cut' Live.
pose proof(Yaa _ _ _ _ Lex)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ RvS Ru))as Mu.
destruct(Yhjv f Wf)as[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- exfalso;pose proof(Yf2 _ _ _ _ _ xs Lex Here)as InA;rewrite(proj1 no_selection_calls_in_body)in InA;destruct InA.
- exfalso;pose proof(Yf2 _ _ _ _ _ xs Lex Here)as InA;rewrite(proj2 no_selection_calls_in_body)in InA;destruct InA.
- exact(YhjU input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_introl eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(YhjR head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj2 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- exact(YhjR head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj1 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- assert(KeyU:Ya u(strlit "authority")key).
{ destruct selection_shapes as(_&_&_&_&_&_&_&Keep).
unfold Ya in*;rewrite(Yjq _ _ _ _ _ Keep Lex);exact Auth. }
exact(Yhju head head0 u t ls child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR start q xs b rt o initial key M(Yac _ _ _ D)Global0 W S Dist(Yp9 _ _ _ _ _ _ LexBody Lex)Here Enter Ev Fin Init InitCap KeyU FWb Outside Live).
- exact(YhjU input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_intror eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(YhjV input ctxt s0 k head hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st D Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord q xs u b ls rt o t Lex Here Enter Ev Fin Live).
- exact(Yhjt input ctxt s0 k head hs edel depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live).
- exact(Yhjp input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live). }
exact(Yhi2 hs last r Q lower Mh Run Flow Cut Same0(YhjT head start hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR lower M RvS Pre Ord Fr Own Outside Writer)Writer Qhs).
Qed.
End QcEd.
Module QcEe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qfr Qg8 QcB QaQ QbKQ Qj5 QaC Qas Qat QfG Qbs Qae Qad QaM Qdg QY Qab Qaj QJ QG QQ QN QT Qac QaH Qfv QU Qah Qai ProtectedGlobal.
Import Qhx Qan Qay QaG QSN QWM QbU Qao QUN QxB QlD Qbn QHr QF5 QTe.
Import alignment.
Import Qay Qai.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qa7 Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj Qhf Qan Qeq QbY Qab Qay Qau Qfw QaE.
Import Qbs QbU QaC Qa8 Qcw QcY Qat Qao.
Import panSem.
Import QHr Qau Qa8 Qat QlD QU Qad Qae QQ QJ Q6M QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau Qi7 QU QaC Qae Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QaG Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import Qac.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qan Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH Qat QaT Qau Qcw QLw QaM QaX Qhf Qeq QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qeq Qa7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qan Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker Qac.
Import Qab QaC QbU QaQ Qa7 QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qat Qau Qae Qv8 QaE.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qan Qc7 QaM Qiz QlD Q5B Qas QaT.
Import Qfr Qg8 QdB Qac Qau Qa8 Qat Qae QJ Qad QY Qab QQ QG QN QT QU QaP.
Import QaQ QaC QbU Qcw Qln.
Import pan_commonProps.
Import Qas Qfw QaE Qit.
Import Qln.
Import QUN Q0d.
Import QaG Qdg QWM Qfr Qj5 QcF Qb0j Qb3e QbU QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 Qay Qbb QaC QaQ Q5B Qh7 Qhx Qcw.
Import QaT.
Import QTe QxB QnJ Q8c QHr QlD Qau Qat Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeq Qeg.
Import QN QT QJ QY Qad Qac SiteTracker Qae QU.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qan Qah Qdu QpM Qaj Qbn QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M.
Import Qa7 QTe QHr QaE Qay Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 Q5B.
Import QrD QeL SiteTracker.
Import QUN QpM QbJd Q0d QaC QaT QbU Qeq Qau Qa8 QlD Q8c QaM QfR Qcw Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhQ Qdg QF5 QxB QaMl QQ Qdu QaQ Qj5 Qat Qfr Qg8 Qac Qah QWM Qb0j Qbn Qhx QJ QaP QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QG QkC QcF QY Qad Qae.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QT QN QfG QaG QaH QJ QY Qa4 QaR Qab QU.
Import Qao Qac FrameIterationWork Qaj.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 Qbn QfR QaM Qrl.
Import QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbL Qo3.
Import Qj5 Qg8 Qa6 Qgn.
Import QXJ QHr QTe QlD QaQ Qaj Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Q5B Qao.
Import QdB QY Qay Qas Qab QU Qac QaP QqP Qbb Qcw Qb2s.
Import Qg7.
Import Qa8 QaC Qau QaT Qan Qah QQ Qai Qae Qad Qat QT Qa7 QcY QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL QbU QaG Qadp.
Import Qg7.
Import Qay.
Import QaQ QaC Qau Qa8.
Import QaT Qa7 Qeq QcY.
Import Qbs.
Import QbM.
Import Qdg QaH.
Import Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QU2.
Import QlD Qi7.
Import QDC.
Import QRI.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBF Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4L.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz.
Import Qfv Qhz QiS Qje Qaqq.
Import Qbn Qjz QAt QjT QaX QbY Qfw QaE Qa8 Qcw Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 QbZ QSV.
Import QbM Qbq QbA6 Qos QaC QaT Qau Qat QbU QaG Qay Qg7 QSK Q5B Qeq Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import SiteTracker QxB.
Import Qagi.
Import QbKM Qdg QiP QfG.
Import Qdu Qaj QaCn QbL Qc7 QaH Qa7.
Import Qac Qan Qhf QaM QhQ QT QU QkC QaMl Qah QaP QQ QWM QcY Qai Qaqw Qgv QJ QY QN Qae QG Qad QbKO.
Import Qao Q7L QaC QbU Qas QaT Qat.
Import Qhx.
Import Qdu Qab Qbn QQ QG Qac Qbs Qae QcB QaQ QU QN QT ProtectedGlobal QcF.
Import Qad QsC QDK QDT QJ QY Qi7 Qaj QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDK QbIU QUN QHr QTe Q5B Qas.
Import Qhx Q6M Qaj QcDL QxB.
Import Qfr Qg8.
Import QpM SiteTracker.
Import QbJd.
Import ProtectedGlobal.
Import Qrl Qbb QaP Qau Qa8 QlD QG QT QN QJ QY QQ Qao Qbs Qab QU Qac Qad Qae.
Import Parameters.
Import Qgv QcB QHR Qww Qbs Qfr QaQ QaC Qas QbU Qac Qg8 QcDL QQ QG QY QaM QaX QaE Qo3 Qrl Qae.
Import Qit QbL Qdv.
Import QT QN QU Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import Q6M QxB Qan QG Qe9 QiP Qai Qc7 QT QU QaM QQ Qac Qab QJ QY Qae Qad QN Qbs.
Import QbJd QcDJ QcDK QcDX QTe Qww Q7O QcEG QcDl QcEI QcEd.
Open Scope N_scope.
  Theorem Yhjx input ctxt s0 k(head depth after edel:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib jl initial:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgP head ->reached QG.entry_call start YeH st ->reached YeH st YgP head ->reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya1 depth YgP head ->panSem.code edel=Yi ->reached YcA edel YgP head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yib=Some(ValWord wsF) /\FLOOKUP(globals u)YaG=Some(ValWord nib)) -> (forall q u,reached YgP head q u ->YF u child) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall hs,lreach YgP head Yi7 hs ->forall p u,reached Yi7 hs p u ->YbF u jl) ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->Yn head initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx in forall s o t,lreach YgP head Y2H s ->evaluate(Y2H,s)=(o,t) ->YaZ o ->lower<=clock t ->J s ->J t.
Proof.
intros D start Rhead Visit RtH AtD Eqd Lay RDH Cdel RdelH U P RoomW RoomN Sp BsH Keys ActAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames W S Dist FWs Init InitCap watch Outside J s o t Lex Run Flow Cut Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Lex)as Rsite.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rhead Rsite))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
assert(Rtest:reached YgP head YEe s).
{ pose proof Rsite as R1;rewrite Shape in R1;exact(reached_child _ _ _ _ _ _ R1(QJ.seq_left_run _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Rhead Rtest)as Rsel.
pose proof(reached_trans _ _ _ _ _ _ RtH Rtest)as Rtl.
pose proof(reached_trans _ _ _ _ _ _ RDH Rtest)as RD.
assert(EvAll:forall q u,reached YEe s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child))by(intros q u Rq;exact(ActAll q u(reached_trans _ _ _ _ _ _ Rtest Rq))).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@YhiW _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
assert(Flow0:forall o0 m,evaluate(YEe,s)=(o0,m) ->YaZ o0 ->lower<=clock m ->J m).
{ intros o0 m Sel Fl Lo.
exact(YhjN input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o0 Sel Fl Lo Js). }
refine(Yhhz s t o J lower Ms SameJ _ _ _ Run Flow Cut Js).
- intros r m Sel Fl Lo _;exact(Flow0 _ m Sel Fl Lo).
- intros m Sel Lo _;exact(Flow0 None m Sel Logic.I Lo).
- intros m key r last Sel K Nz _ RunB FlB CutB.
pose proof(evaluate_clock _ _ _ _ RunB)as Cm;change(clock last<=clock m)in Cm.
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
pose proof(Yhhw head s(proj1 Mh)Lex)as Zero.
pose proof Js as((LayS&RestS) &PLs).
pose proof(YhiD written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s m key Ms LayS Zero Sel K Nz)as LayK.
pose proof(conj(conj LayK RestS)PLs)as JsK.
destruct(YhjQ input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib key lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Sel ltac:(lia)K Nz JsK)as(Jm&KRm&Fit&Words).
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Guard:eval m Yfki=Some(ValWord(n2w 1))).
{ rewrite(Yhhx m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof Lex as P0;rewrite Shape in P0.
pose proof(lrs _ _ _ _ _ _ P0(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(LexB:lreach YgP head Yi7 m)by exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
pose proof(Yaa _ _ _ _ LexB)as RB.
assert(QK:forall x,YcM key 20 x ->exists b len,(fun b0 len0=>b0=key/\len0=24)b len/\YC b len x)by(intros x W0;exists key,24;split;[split;reflexivity|exact(Words x W0)]).
destruct(Yhjw input ctxt s0 k head m edel head depth after last child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key jl initial lower r D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDH RB)(reached_trans _ _ _ _ _ _ RtH RB)Visit Cdel(reached_trans _ _ _ _ _ _ RdelH RB)U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Sp(fun p0 u0 R=>proj1(Keys p0 u0 R))OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl(JNames m LexB) (fun p0 u0 R=>ActAll p0 u0(reached_trans _ _ _ _ _ _ RB R))Rhead W S Dist FWs LexB Init InitCap Outside RunB FlB CutB(conj Jm KRm))as(((LayL&RestL) &PLl) &_).
exact(conj(conj(Yfor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ LayL)RestL)PLl).
Qed.
End QcEe.
Module QcEf.
Import QZ.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw SiteTracker QbM Qw4.
Import QwY QU1 QQa QhQ QZ QT Qao Qnr QJ Qab QiS Qje QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QZ Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz Qdu QJ QT QU1 Qao QZ Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QT QJ QZ Qab QF5 QxB.
Import Q8V FrameIterationWork Qex Qgz QaH Qao.
Import Relations.
Import Qbq Qa4 FrameIterationWork Qex Qa3 QZ QaR QaH.
Import panSem.
Import Qbz Qao QZ Qa3 Qab.
Import lemmas.
Import QT QaZ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QZ Qao Qa3 Qoa Qa6 QaZ QJ Qae.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QT QJ QPa QPO Qoz Qtb QbL QZ Qao QBF Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QZ QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBV Qtb QzD Qa4 QBy QBW QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QuX QbZ.
Import Qem QRI.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpM QRU Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import QaZ Qcu QjJ QcB Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRn.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw4.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4L.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaH QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qbb Qao QZ Qa6 QT QnJ QaZ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBF MessageFields.
Import QwY Qje QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import QaZ Qub Qbq QbM.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae QaT QZ Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QaM Qab QbM.
Import QaH Qae Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QZ Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qje Qaqq.
Import Qjz QAt QjT.
Import Qhf Qfw.
Import Qoa QLu.
Import QSK Qub.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDK QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import QbY.
Import QbZ.
Import Qt8.
Import Qh7.
Import Qg7.
Import Qoz QTO Qhl Qeg Qj7.
Import FrameIterationWork.
Import QTP Qgb.
Import Qrl Qex QvO Qa4.
Import QLe QNp.
Import QhQ Qb0z QcCk.
Import Qacu.
Import QaMt QZT QBa.
Import QyC QO1 QQA QcB QbKQ Qj5 QfG Qbs QaH Qfv QSN QWM.
Import Qdu QcF.
Import QaT.
Import QxB QbM.
Import QaX Qa3 Qa6 QIy.
Import Qhx ProtectedGlobal.
Import QbL QF5 QbLV.
Import QpM SiteTracker.
Import Qbb Qas QTe Q6M Qi7 Qv8 Qao QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD.
Import QdB Qau Qa8 Qae QJ QZ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qln.
Import Q0d.
Import Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qbb Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker Qae QZ.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpM QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M.
Import QTe QxB Qc7 Qas.
Import QrD QeL SiteTracker.
Import QpM Q0d QaT Qau Qa8 QlD Q8c QaM QfR QaMl Qdu Qj5 QWM Qab Qb0j Qhx QJ QaP QT.
Import ProtectedGlobal.
Import QaZ Qao QZ QkC QcF Qae.
Import HostMemory.
Import QbCq Qa4 QaZ Qgn QfR Qrl.
Import QeL.
Import Qi7.
Import Ql8 Qo3.
Import Qj5 QTe QlD Qao.
Import QdB QaT Qau Qas Qab Qa8 QqP Qb2s.
Import Qbb.
Import ProtectedGlobal.
Import Q6M.
Import SiteTracker QxB.
Import QkC QiP QfG.
Import Qdu QaCn QhQ QbL QZ Qc7 QaH QT Qhf QaM QaMl QaP QWM Qaqw Qgv QJ Qae.
Import Qao Q7L Qas QaT.
Import Qhx.
Import Qdu Qab Qbs Qae QcB QT ProtectedGlobal QcF.
Import QsC QDK QDT QJ QZ Qi7 QaZ QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIU.
Import Qhx Q6M QcDL QxB.
Import SiteTracker.
Import ProtectedGlobal.
Import Qrl Qbb QaP Qau Qa8 QlD QT QJ Qao Qbs Qab QZ Qae.
Import Parameters.
Import Qgv QcB QHR Qbs Qas QcDL QT QZ QJ Qab QaM QaX Qo3 Qrl Qae.
Import Qit QbL.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import Q6M QxB Qe9 QiP Qc7 QT QaM Qab QJ Qae Qbs.
Import FunctionalExtensionality PropExtensionality.
Import Qj5 QBa Qfv QaH QbL Qao QfG Qbb QaZ QTe.
Import QT QJ QcB QaP.
Import QaT Qau Qbs Qae QZ Qab.
Import Q7O.
Open Scope N_scope.
  Lemma Yhjy {F}(s t:state 64 F)tx:Yc7 s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yc7 t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yn;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yl;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
  End QcEf.
Module Q14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QaH Qag Qjv Qai Qnh Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qae Qad Qah QU Q9Y Qpk QaX Qa5 QjV Qul Qgq QdV QY Qbv Qyf QwG QHz QlD QbU Qb2 Qb3R QDW QZ3 Qfr Qg8 QaC Qhj Qas Qbs Qbj Qba QaT QcCp Qr7 QbIL.
Import panSem.
Import QaT Qau Qbs Qae QU Qab.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import Qaf QU QhQ Qf0 QaM Qa5 QdV QaX Qa3 Qa6 Qgq Qad Qaj Qbb QQ Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpk QjV Qul Qag QIy Qac Qww QDW Qjv QcDY Q7O QcDb Qau Qbs QlD QfG.
Import QY Qba Qbj Qr7 Qg8 QTe QxB SiteTracker.
Import QwG QdV Qgq Qa5 QaX QBa QbKQ Qao QcCp Qfr Qhv Qnh Qas QcDc QcCs Q2K QaE.
Open Scope N_scope.
  Definition Yhjz {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc -> (exists bo arr pl rows n bs c protected,YPd start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbV sc msg 152/\YbV sc msg 160).
Lemma Yhk0 {F}(start:state 64 F)lower:Yhjz start lower ->YhhR start lower.
Proof.
intros Pk sc R T;destruct(proj1(Pk sc R T))as(bo&arr&pl&rows&n&bs&c&pr&Cat&BsA&_).
exists bo,arr,pl,rows,n,bs,c,pr;exact(conj Cat BsA).
Qed.
Lemma Yhk1 {F}(start:state 64 F)lower:Yhjz start lower ->YhhI start lower.
Proof. intros Pk sc msg R T M;exact(proj2(Pk sc R T)msg M). Qed.
  Definition Yhk2 {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\storage_before s tx fence/\Yc7 s tx/\w2n log+YP<=w2n arr+128.
Theorem Yhk3 {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YPd start sc bo arr pl rows n bs c protected ->reached YcQ sc YhK e ->Yx e=Yx sc ->follows_route Y0Q YhK e(YrP(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 -> (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) ->Yhk2 o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA JB.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&Jsc&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&Cold&StB);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:YpJ sc msg).
{ apply(YbeJ start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLX start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y2q sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypn++[seq_first;conditional_no])YhK e(YrP(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVP e mid r C Pre)as(_& ->).
pose proof(Yecw _ _ _ Tail)as ->.
destruct(YMP e mid YdR top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yab top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YBi k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdR top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(Y9n sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yaj(YNh(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
assert(Jo:FLOOKUP(globals o)(strlit "journal")=Some(ValWord log)).
{ rewrite Go,(YBi _ journal_alloc_key e mid YdR top fp sp C Ptr Ord Pre),Ge;exact Jsc. }
assert(So:storage_before o tx fence).
{ apply(YEq sc o tx fence StB).
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- apply Keys;cbn;auto.
- intros a Lo Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
assert(Rsc:Yc7 sc tx)by exact(YhiI sc bs tx fence top Cold H ltac:(lia)).
assert(Ro2:Yc7 o tx).
{ apply(YGw sc o tx top stop Rsc H).
- unfold Yn;rewrite Go;exact(proj1 New).
- pose proof(proj1(proj2 OrdNew));lia.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- lia.
- intros a Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact(conj ArrF(conj Jo(conj So(conj Ro2(JB log Jsc)))))]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Theorem Yhk4 input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->Yhk2 o msg ->Yhk2(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF&Jo&So&Ro2&JBo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&BsTx0&TxF0&FM0&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YS8 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yap _ _ opening_heap_table(YfN,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:YfgX o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeEI key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yap key _ C(YfN,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YHA o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
pose proof(Yap _ _ opening_journal_table(YfN,set_locals ls(dec_clock o))(proj1 Mo)opening_journal_check _ t Run)as Jt.
assert(Jp:FLOOKUP(globals prep)(strlit "journal")=Some(ValWord log))by(change(FLOOKUP(globals t)(strlit "journal")=Some(ValWord log));rewrite Jt;exact Jo).
assert(Sp:storage_before prep tx fence).
{ apply(YEq o prep tx fence So).
- exact Dom.
- change(FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals o)(strlit "ts"));apply Names;cbn;auto.
- intros a Lo Hi;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
assert(Rp:Yc7 prep tx).
{ apply(YGw o prep tx h h Ro2 Ptr Ht(N.le_refl _)Dom Byte);[lia|].
intros a Ha;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns.
exact(conj S(conj I(conj Low(conj Room(conj Regions(conj Packet(conj BsA(conj ArrF(conj Jp(conj Sp(conj Rp JBo))))))))))).
Qed.
End Q14.
Module QcEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QaH Qai Qf0 QJ QG Qaj QQ QT Qfv QbL Qah QU QaT Qau Qbs QlD QfG Qdg QaJ QaG.
Import QTe QxB SiteTracker Qaq.
Import Qaw QwG QdV Qgq Qa5 QaX QBa QbKQ Qao Qas QZ.
Import ffi.
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qaj Qdu QaJ QbD QU.
Import Qnw QaG SiteTracker QbM Qw4.
Import QwY QU1 QQa QhQ QZ QT Qao Qai Qnr QJ Qab QG Qdg QiS Qje QQ Qah Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbM Qai Qaq QJ QbD QG QZ Qao QaG Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QaG QQ Qdu QbD Qaj QG QJ QT Qaq QU1 Qao QZ Q9d Qm3 QbQg QQa.
Import list.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM.
Import QT QU QaP Qao QaG QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ QbD Qaq Qaj Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG Qaw QaR Qah Qkt Qa4 Qex QaJ QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah QU QZ Qab QF5 QxB Qaq Qai Qdg.
Import QaG Qaj Q8V FrameIterationWork Qex Qgz QaH Qao.
Import Relations.
Import Qbq Qai QaJ Qa4 FrameIterationWork QU QaG Qex Qa3 QZ QaR QaH.
Import panSem.
Import Qbz Qao QZ Qa3 Qab.
Import lemmas.
Import QT QU QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 QaG.
Import FrameIterationWork.
Import QzF.
Import Qai QT QU QQ QZ Qao Qa3 Qoa Qa6 Qa5 Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL Qaq QbD QCI.
Import Qbq.
Import finite_map alist.
Import QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL QZ Qao QBF Qaj QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QZ QaR QfR.
Import Qa3 Qf0 Qgz.
Import Qaq Qdg ProtectedGlobal.
Import QaJ QkC QiP QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBV Qtb QzD Qa4 QBy QBW QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk Qdg QuX QbZ.
Import Qem QRI.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpM QRU Qzt Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import Qcu QjJ QcB Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QU QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY QdV Qhx Qah QaJ Qeg Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qa5 Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qf0 Qa3 Qgq QwG QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRn.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw4.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qai Qbq QdV Qoz QaX QaJ QaG Qgv QG5.
Import Q4L.
Import Qzk.
Import FrameIterationWork Qex Qf0.
Import QvO.
Import ProtectedGlobal.
Import Qaj QaH QG Qah QbD Qaq QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz Qaw QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao QZ Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBF MessageFields.
Import QwY Qje QiS Qjz QaG.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import QbD Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx Qgq QdV QbL Qbb Qg7.
Import Qas.
Import Qai.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qa5 Qaq Qah QaT QG Qaw QZ QU Qaj Qhf QaJ QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 QaT QaYE.
Import QG QaM Qab QbM.
Import Qdg QaH Qaj QaJ Qaq Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import Qaw Qah QPj QbD.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU QZ Qao QQ Qa6 QaG Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qje Qaqq.
Import Qjz QAt QjT.
Import Qhf Qfw.
Import Qoa QLu.
Import QSK Qub.
Import Q6M.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDK QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import Qc7 QbY.
Import QbZ.
Import Qt8.
Import Qh7.
Import Qg7.
Import Qoz QTO Qhl Qeg Qj7.
Import FrameIterationWork.
Import QTP Qgb Qrl Qex QvO Qa4.
Import QF5.
Import QLe QNp.
Import QhQ Qf0 Qb0z QcCk.
Import Qacu.
Import QaMt QZT QaJ QBa QCQ.
Import QyC QO1 QQA Qaw QcB QbKQ Qj5 Qas QfG QaM Qdg QaH Qfv Qah Qai ProtectedGlobal.
Import Qhx QaG QSN QWM.
Import QbD Qdu QcF.
Import QpM SiteTracker.
Import Qa8 QG QJ QT QdB QaP QxB Qa5 Qao QlD QbM Q5B QcCv QaT Qau Qbs QU Qab QdV QaX Qa3 Qa6 Qgq Qaj Qbb QQ QbL QIy Qaq QZ Q14.
Open Scope N_scope.
  Theorem Yhk5 input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhjz start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcQ sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0Q YhK e(YrP(strlit "process_message"))w ->Yx w=Yx o ->reached YcQ sc YhK e ->reached(YrP(strlit "process_message"))w YaA p ->lower+1<=clock p ->Yhk2 p msg.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOz _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(proj1(Warm sc Rc Early))as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA&JB).
pose proof(Yhk3 start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yac _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA JB)as Scan.
pose proof(Yhk4 input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
exact ScanP.
Qed.
Definition Yhk6(fname:mlstring)(start:state 64 HostMemory.HostMemory)lower:=forall p s child msg bs pl rows n bo arr tx log buf fence first,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->YF p child ->YH child ->Yl p child 112=Word msg ->Yvb p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child ->Yhk2 p msg ->YhhL p msg ->forall en,reached preparation p Ya1 en ->Yx en=Yx p ->forall site args,YN site fname args ->YcR Ya1 en(fun u=>Yvb u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)site fname args.
End QcEg.
Module QcEh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QG QN QJ QaT Qau Qas Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz.
Import extra.
Import SiteTracker QbL Qcb.
Import QgF Qbg.
Local Definition price_site(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "check_transaction")|_=>false end.
Local Example admission_after_output:forallb(cut_entry Yim price_site Yv3)(functions guestAst)=true/\ Yfu Yim price_site Yv3 QG.entry_call=true/\ Yfu Yim price_site Yv3 Yf4=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcEh.
Module QcEi.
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
Import Qagc QaD QT Qaan QU QQ Qac QJ Qab Qbk QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagd QdM Qbk QcG Qaa QbXR QCO.
Theorem Yhk7 {F} root(start b t:state 64 F)balance hp rv:mapped start ->reached root start(YgNz balance)b ->Yn b hp ->w2n hp<=w2n Yy ->YgO1 b balance ->evaluate(YgNz balance,b)=(Some(panSem.Return rv),t) ->exists mid,reached root start YxN mid/\evaluate(YxN,mid)=(Some(panSem.Return rv),t) /\ YdTy b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yy/\ Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YaE _ _ b t rv(eq_refl:falls_through Y00=true)Run)as(u&Copy&Rest).
destruct(YdU0 b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(YaE _ _ u t rv(eq_refl:falls_through(YgNy balance)=true)Rest)as(mid&Put&Commit).
assert(Width:forall v,eval u(YgNx balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YE8]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgO0 u _ _ v Ev);lia. }
set(off:=YgNw balance);assert(Small:off<=8)by(unfold off,YgNw;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yo;pose proof(w2n_lt Yy);lia).
destruct(YNo _ _ u mid None _ 32(Ybg u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yy);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeUt u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YE8];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QcEi.
Module QcEj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat Qay Qas Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Qbj QT.
Import QaM QwH ProtectedGlobal Qak QEm.
Import QHm Qiz Qfn Q9J Qbw.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qaan QbXS QxO Qbs QVw Qb32 QcEi.
Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrG balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(YrG balance)s YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcK bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YC b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrG balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgO1 b balance).
{ intros Bal x X;apply(YgO4 start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhk7 _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y18 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yekw bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcEj.
Module QcEk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qad Qae QbG QcP Qat.
Open Scope N_scope.
Import QcA Qau QbO Qa8 Qb2 Qe3 Qb3O QUf QdB QQ.
Import Parameters.
Import QIE.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:let builder:=BuilderKeyBuffer buf in mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log -> (forall nm,List.In nm[strlit "bs";strlit "ts";Yag false;strlit "bal_accounts"] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M(G&Ext&Xapart) (h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Align Span Before Past Aft Fl D B W Names.
destruct G as(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yn in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof(Names _(or_intror(or_intror(or_introl eq_refl))))as Name.
pose proof(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))as Accounts.
assert(Limit:w2n log+YP<=floor)by lia.
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YP).
{ left;unfold YbC;right;right;right;left;right;auto. }
assert(Bo:YoL s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|lia]]. }
assert(Tf:YoL s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YC b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Ydo s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YP base len Journal Seg)as Out.
unfold YC in Cell;unfold YU in Out;apply W;lia. }
destruct(Ye9v s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
split.
{ split.
- exists next,old,fresh;split;[exact Ht|split;[exact Align|split;[lia|split;[lia|split;[lia|]]]]].
rewrite(Names _(or_introl eq_refl)),(Names _(or_intror(or_introl eq_refl))).
split;[exact Bs|split;[exact Ts|split;[exact Bt'|split;[exact Tt'|split;[exact Unique|split;[exact After|]]]]]].
intros base len Reg;specialize(Bounds base len Reg);lia.
- split.
+intros top P base len Reg;unfold Yn in P;rewrite Ht in P;injection P as<-;pose proof(Ext hp H base len Reg);lia.
+intros top xs ys P Bl Tr All;destruct(YqU t next top bs tx _ _ old fresh xs ys _ _ Bt' Tt' After Bl Tr All)as(<- & <-).
exact(Xapart hp old fresh H Block Tx Gr). }
exists next,parts,records,zones;split.
- exact(Yemc s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(YqU s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yn in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(YqU t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yf8 s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Ydo s hp r base len Ready Seg).
unfold YC in Cell;apply W;lia.
Qed.
End QcEk.
Module QcEl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit Qa0 Qae Qaa Qat QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QcEk QkY QJC QT Qe3 Qab QJ QU Qay QaT Qac.
Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,extra b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0w(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code en fin false row tab key value rv Le Ce Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body)as(Lf&Cf&Keep).
split;[change(YcK bs pl rows n bo arr tx log buf extra(Yj t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_&_&Hi);destruct W;lia|exact Away].
Qed.
End QcEl.
Module QcEm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QhD QaE Qit QbC Qa0 Qae Qaa QbG QcP Qat QZ.
Open Scope N_scope.
Import Qau QbO Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QcEk QkY QJC QT Qe3 Qab QJ QU Qay QaT Qac Qb2h.
Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\Yl t storage 56=Yl s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0w(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YcyJ en fin rv(proj1(path_mapped _ _ _ _ M At))Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal(@globals _ _)Frame)).
rewrite Gf,(Names(strlit "journal")ltac:(cbv[YxH List.map List.In];tauto)), (Names(strlit "journal_cap")ltac:(cbv[YxH List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:Yl en tx 32=Word storage).
{ unfold Yl;rewrite Write;[exact Slot32| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yeku bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))as(Stable&Root).
change(Yl(Yj t)tx 32=Word storage/\Yl(Yj t)storage 56=Yl s storage 56).
rewrite Frame;split;[exact Stable|];change(Yl fin storage 56=Yl s storage 56);rewrite Root.
pose proof Layout as((h&os&fs&Hp&_&_&_&_&_&_&_&Trs&_&Group&_) &_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Trs InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl s tx 32=Word(Yq q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(Seg:YV q(Yq q)88)by(left;auto).
pose proof(Ydo s hp q _ _ Ready Seg)as(_&LimitQ).
assert(Jr:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx log YP).
{ left;unfold YbC;right;right;right;left;right;auto. }
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold YU in Away.
unfold Yl;apply Write;rewrite Addr,Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcEm.
Module QcEn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0 Qat QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ Qay QaT QcEl QcEm QDH Qa0 QaA.
Import extra.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YFd TransactionWrite expr out,s)=(None,t) ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ (forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\ Yl t storage 56=Yl s storage 56) /\ forall b len a,extra b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YFe TransactionWrite)=Some(ValWord tab))by(exact(YDf s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFe TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Lz&Cz&Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Jz&Capz&Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End QcEn.
Module QcEo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0 Qat QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ QU Qay QaT QDH QaD Qa0.
Import extra.
Import QcEn Q8l QbPu Q1F Qdj Qaar Qaj Qaan QSv QaD QcG QhJ.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl s tx 32=Word storage/\ Yep s storage.
Theorem ordinary_sender_commit(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\sender_commit_invariant v/\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,Yep,Yl,kept in*;rewrite Mem,Gl;auto 9. }
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd3E P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg1r P key Data _ _ s t val ret M(Build s M Inv ltac:(intros b len a X Y Z;reflexivity))Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold sender_commit_invariant,Yep;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y3u u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRv u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma sender_commit_frame(u v:state 64 F):Yj v=Yj u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yj v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yj v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yj v))(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl(Yj v)tx 32=Word storage/\Yep(Yj v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxN,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAB(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3K s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q(sender_commit_frame s en Entry Inv)A V Body)as(I&W).
pose proof(eq_trans(Ykd _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(Yj t)a=memory(Yj s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
End QcEo.
Module QcEp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz Q55 Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qbs QVw QcEj QcEo QbXr QaE Qun.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\ forall b len a,regions b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Ywd input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit)as(Ifin&W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]]. intros base len a R InWord Away;change(memory(Yj t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.
Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ forall b len a,regions b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv&_&_&W).
exact(conj Inv W).
Qed.
End QcEp.
Module QcEq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import Q7Z Q7f QaM ProtectedGlobal Qak QEm.
Import Qkp Q8J QHm Qiz Qp9 Q8l Q55 Qbo Q7u QaV.
Import extra.
Import Q5r Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2z Qb2j QIm Qbs QbXr QaE Qdj QcEp Qb33 QRA Qs6 Qey QcV QVw Qb2y QbXR.
Local Abbreviation cut:= (before_mark Ye0 Yqg).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YQt allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YrG balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YrG balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem ordinary_edits_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Yf4 price YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j Ye0 Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) ->inv s ->inv e/\ forall b len a,regions b len ->YC b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YC b len a ->w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.
Theorem ordinary_edits_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) -> (forall u v r,reached Yf4 price YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(intros b len[[_ Hi]|[-> ->]];lia)Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.
Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed(fun _=>True)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(auto)ltac:(auto)ltac:(auto)Init Logic.I)).
Qed.
End QcEq.
Module QcEr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qai QG QN QJ Qae QaT Qau Qat Qay Qas Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qbs QT.
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q9J.
Definition Yhk8(extra:word 64->N->Prop) (pl bo b:word 64) (len:N):=extra b len \/ (b=pl/\ len=64) \/ (b=bo/\ len=72).
Lemma Yhk9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcK bs pl rows n bo arr tx log buf extra s ->YcK bs pl rows n bo arr tx log buf(Yhk8 extra pl bo)s.
Proof.
intros(G&Ext&Apart);split;[exact G|split].
pose proof G as(h&_&_&Hp&_&_&_&_&_&_&_&_&_&_&Bound).
- intros hp Ptr b len[I|[[-> ->]|[-> ->]]];[exact(Ext hp Ptr b len I)| |];unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;apply Bound.
+left;right;left;auto.
+left;right;right;right;left;left;right;left;auto.
- intros h os fs H Bl Tr Gr item I b len c k[O|[[-> ->]|[-> ->]]]Seg.
+exact(Apart h os fs H Bl Tr Gr item I b len c k O Seg).
+exact(proj2(proj1 Gr item I)pl 64 c k(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Seg).
+apply(proj2(proj1 Gr item I)bo 72 c k);[left;right;right;right;left;left;right;left;auto|exact Seg].
Qed.
Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C(Fit&Cover)Name Run Cut.
pose proof(Yhk9 s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=Yhk8 extra pl bo)in*.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len[R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia]. }
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv D At Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_&_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yl;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcEr.
Module QcEs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qah QQ QG QN QJ Qaf QY QaT Qau Qat Qay Qas Qaa QZ Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qbs QT QcEr Q5r QbXW Qgu QlG Qoy Qag Qeq Qaw QxR.
Theorem YhkA {F}(s t:state 64 F)rv bs pl rows n bo arr tx log buf extra:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->extra(YD bs)64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n bo ->w2n(YD bs)+64<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) -> (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Proof.
intros M L Own Key PlFit KeyLow BoFit TxFit Run.
pose proof(Yhk9 s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=Yhk8 extra pl bo)in*.
destruct(Yeks bs pl rows n bo arr tx log buf reg s t rv M Lh(or_introl Own)Key KeyLow TxFit Run)as(_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yl;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhkB input ctxt s0 k m s t rv pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Ydn false)m ->reached(Ydn false)m YsD s ->Yif start pl ->evaluate(YsD,s)=(Some(panSem.Return rv),t) ->forall a,w2n pl<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Path Digit Run a A.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgOC start m M(Yac _ _ _ D)(YHh _ _ D)At)as(_&ws&Hp&W).
assert(Name:FLOOKUP(globals s)Yib=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key Yib YLZ(Ydn false)=true)Path));exact W. }
apply(YeOu start s t ws rv M(reached_trans _ _ _ _ _ _ At Path)Name Run a).
specialize(Digit ws Hp);lia.
Qed.
End QcEs.
Module QcEt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qe3 QQ QG QN QJ QY QaT Qau Qay Qas Qaa QZ Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q55 Q7u.
Import extra.
Import Qb2o Qb2y SiteTracker QxR QbL Qcb.
Import Qb2z QcEs Qgu Qun QqP QhV.
Definition YTF {F}(s t:state 64 F)pl bo:= (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Lemma YhkC {F}(s u v:state 64 F)pl bo:YTF s u pl bo ->YTF u v pl bo ->YTF s v pl bo.
Proof.
intros(P&B)(P' &B');split;intros off I;[exact(eq_trans(P' off I)(P off I))|exact(eq_trans(B' off I)(B off I))].
Qed.
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->reached QG.entry_call start(Ydn false)m ->reached(Ydn false)m checked_account_tail s ->Yif start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->YTF s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>YTF s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcK bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(Yo1 input ctxt s0 k out _ u D Out Visit)as(owner&Bs&Sk).
pose proof Lu as((_&_&_&_&_&_&_&_&B&_) &_);rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(YD bs)64)by(left;split;[apply active_key_region|lia]).
apply(YhkC s u v pl bo Wu).
exact(YhkA u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia)Key ltac:(lia)Cr). }
assert(Price:forall(u v:state 64 HostMemory.HostMemory)r,reached checked_account_tail s YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) ->YcK bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(YhkC s u v pl bo Wu).
pose proof(YhkB input ctxt s0 k m u v r pl D At(reached_trans _ _ _ _ _ _ Path Visit)Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt arr);lia);lia. }
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key D Out Site Floor Low Buf ltac:(lia)Tx Data Code Price Run(conj L(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_&_&W).
exact W.
Qed.
End QcEt.
Module QcEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW QuP Qbg.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QcY Qks Qjb QlU QDZ Qcb Qno Qd3.
Theorem YhkD input ctxt s0 k out p u pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out p u ->Ybd start pl ->exists nib,FLOOKUP(globals u)YaG=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start At Later Order;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcvU input ctxt s0 k st D Reach)as(bs&nib&B&Nib&Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists nib;split.
- rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Reach)Stable Full));exact Nib.
- apply Order;exact(eq_trans(eq_sym(Y5L input ctxt s0 k st D Reach))Nib).
Qed.
End QcEu.
Module QcEv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Q0I Q8l Q55 QU6 Q7u Q9J Qbw.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z QIm Qb30 QxO.
Local Abbreviation mark:=(Yfv "acct").
Definition second_account_site:=match first_before mark Ye0 YtI with Some q=>q|None=>Skip end.
Import Qb33 Qb32 QVw Qdj QcEr QcEt QcEu Qd3.
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->Yil tx storage p ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage bound/\ (Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->YTF p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.Qb33.shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(YhkD input ctxt s0 k out _ en pl D Out Here Ord)as(nib2&N2&Nb).
rewrite Nib in N2;injection N2 as<-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nb Sp ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(YTF p z pl bo);apply(YhkC p en z pl bo);[|exact Cells].
change(YTF p s pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.
End QcEv.
Module QcEw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB QQ QN QJ QbC Qa0 QaT Qau Qat Qay Qas QZ Qab QU Qac QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa8.
Import QauV QqP Qbb.
Import panLang.
Import QT QeF Qcw.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q5r QVw Qb2h Qdj.
Section CodeStorage.
Variable storage:word 64.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma YhkE(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Yil tx storage s ->Yil tx storage t.
Proof.
intros M Layout Own Bound Addr Run(Sl&Rt).
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yj en));rewrite Entry;exact Layout).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,extra b len/\YC b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YC;rewrite(YoB addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(SlE:Yl en tx 32=Word storage)by(change(Yl(Yj en)tx 32=Word storage);rewrite Entry;exact Sl).
destruct(Yeku bs pl rows n bo arr tx log buf extra en fin false row(Yq item)addr(n2w 1)rv Le Member Se Me T K V Fit Query Body storage SlE ltac:(discriminate))as(Sf&Root).
change(Yil tx storage(Yj t));rewrite Exit;split;[exact Sf|].
change(Yl fin storage 56=Word(n2w 0));rewrite Root;change(Yl(Yj en)storage 56=Word(n2w 0));rewrite Entry;exact Rt.
Qed.
Theorem YhkF(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage t.
Proof.
intros M Layout Own Key Low Bound Run Above E.
destruct(YeBQ s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory t=memory s);exact E.
- pose proof(Yekq s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof Layout as((hp&_&_&H&_) &_).
pose proof(Yekv bs pl rows n bo arr tx log buf storage extra s u hp(w2n tx)Layout H(N.le_refl _)Above E(fun x Lo _=>Around x(or_intror(ltac:(lia):w2n addr+52<=w2n x))))as Eu.
pose proof(YhkE u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Eu)as Em.
unfold Yil,Yep,Yl;rewrite(f_equal fst Final:memory t=memory mid);exact Em.
Qed.
End CodeStorage.
End QcEw.
Module QcEx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QUb.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q55 Q7u Q0H Qfn Q9J QSQ Qbw QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb2o Qb2z QVw Qb32 QcEw QhV QqP Qb2y Qdj Qun Qcb.
Local Example first_check_lookup:Yekl=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(Yfv "acct")[strlit "sender"]check=Some Yekl/\ arithmetic_prefix(Yfv "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->YcK bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:Yil tx storage en).
{ change(Yil tx storage seen);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory seen=memory s);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia)ltac:(lia)Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->Yil tx storage u ->Yil tx storage v).
{ intros u v Mem E;unfold Yil,Yep,Yl;rewrite Mem;exact E. }
assert(CodeWatch:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcK bs pl rows n bo arr tx log buf regions u ->Yil tx storage u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->Yil tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(Yo1 input ctxt s0 k out _ u D Out Visit)as(block&Global&Key).
pose proof Lu as((_&_&_&_&_&_&_&_&BlockName&_) &_);rewrite BlockName in Global;injection Global as<-.
pose proof(Ywd input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(YD bs)64)by(left;split;[apply active_key_region|lia]).
exact(YhkF storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own Key ltac:(lia)ltac:(lia)CodeRun Above Eu). }
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,YcK bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->Yil tx storage u ->Yil tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h&_&_&H&_) &_).
exact(Yekw bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia)Above Eu(fun a L _=>High a L)). }
destruct(ordinary_admission_suffix_observed(Yil tx storage)input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)ltac:(lia)Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest(conj Lm(conj Cq Em)))as(Lt&Ct&Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(Yil tx storage(Yj t));rewrite Frame;exact Et.
Qed.
End QcEx.
Module QcEy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q55 Q7u Q0H Qfn Q9J Qbw QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb2o Qb2z QqP Qb2y Qcb.
Local Example first_check_lookup:Yekl=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(Yfv "acct")[strlit "sender"]check=Some Yekl/\ arithmetic_prefix(Yfv "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcEr QcEt QcEu Qd3 Qgu.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->reached QG.entry_call start(Ydn false)m ->reached(Ydn false)m check s ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->YTF s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YhkD input ctxt s0 k out _ seen pl D Out(reached_trans _ _ _ _ _ _ Site Seen)NOrder)as(nib&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo Sponge ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)AtM(reached_trans _ _ _ _ _ _ FromM Next)Digit Pl Bo ltac:(lia)Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(YTF s(Yj t)pl bo);rewrite Frame.
apply(YhkC s q last pl bo);[|exact Tail].
change(YTF s mid pl bo).
apply(YhkC s en mid pl bo);[|exact Head].
change(YTF s seen pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End QcEy.
Module QcEz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qai QG QN QJ QaT Qau Qat Qay Qas Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QUb.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz Q55 Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qbs QVw QcEp QcEr QcEt QcEu Qd3.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YTF s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(Yhk9 s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=Yhk8 regions pl bo)in*.
assert(Qh:query_owned reg key).
{ destruct Q as(F&Cover);split;[exact F|intros a W;destruct(Cover a W)as(b&len&R&In);exists b,len;exact(conj(or_introl R)In)]. }
assert(EF:forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros en nib At Nib NB b len R;destruct(YhkD input ctxt s0 k out _ en pl D Out At NOrder)as(other&Name&Bound).
rewrite Nib in Name;injection Name as<-. destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia. }
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg D U P Out Price Site Bo Journal EF ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)as(_&LogStart&LogEnd&W).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold Yl;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcEz.
Module QcF0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qai QG QN QJ QY QaT Qau Qay Qas Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import QHm Qiz Q55 Qbo Q7u.
Import extra.
Import SiteTracker QxR QbL Qcb.
Import Qb2j QIm Qbs Qb33 QVw QbXR.
Local Abbreviation cut:= (before_mark Ye0 Yqg).
Import QcEq QcEz QcEt QcEs Qgu Qd3.
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached QG.entry_call start(Ydn false)m ->reached(Ydn false)m Yf4 price ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->YTF s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>YTF s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Edit:forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name(L&Scan&Empty)Exec Time W.
apply(YhkC s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time). }
assert(Blob:forall u v r,reached Yf4 price YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) ->watch u ->watch v).
{ intros u v r R Exec W;apply(YhkC s u v pl bo W).
pose proof(YhkB input ctxt s0 k m u v r pl D AtM(reached_trans _ _ _ _ _ _ FromM R)Digit Exec)as Keep.
destruct Init as(((hp&_&_&H&_&_&_&_&_&_&_&_&_&_&Bnd) &_) &_).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End QcF0.
Module QcF1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qay Qas Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q55 Q7u.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z Qb2j QIm.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb30 QcEq QcEv QcEx QVw QbXr QcEt QcEy QcF0 Qd3 Qgu.
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e/\ (forall m,reached QG.entry_call start(Ydn false)m ->reached(Ydn false)m Yf4 p ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->YTF p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep).
destruct(YRu Ye0 Yen e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaew YtI eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb30.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb30.Yele p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Yf4 p YtI bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut SB ltac:(lia)ltac:(lia)Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)as(q&Seen&Way&Send&Lq&Cq&Eq&QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YYM start p lower bo M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached Yf4 p check en)by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value D U P Out Here Run ltac:(lia)Rm(reached_trans _ _ _ _ _ _ From AtEn)Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(YhkC p q e pl bo).
+apply(YhkC p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
Qed.
End QcF1.
Module QcF2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qe3 Qai QQ QG QN QJ Qae Qa0 QaT Qau Qas Qcq Qaa QZ Qab QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 QT.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import QS1.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qp9 Q0I Qee Qdj Qc4.
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)m ->caller_path mark YEf alloc(Ydn false)m ->lower<=clock m ->mapped first ->Yob start first bo arr ->Ylu bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->Ya3 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ exists storage,Yl alloc tx 32=Word storage/\ Yep alloc storage/\ w2n tx+72<=w2n storage/\ forall hp,Yn m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
destruct(YPI start pre m M B Site Fresh)as(base&h&Low&Step&Ts&Hp&Al&Size&Tables).
pose proof Group as(_&_&_&_&_&_&_&_&_&T&_);rewrite T in Ts;injection Ts as<-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(YcRP _ _ _ _ _ row I Tables)as(storage&stop&After& ((_&Sl) &Room&ks&ns&ord&half&Layout&Head&Root&Rest) &End).
rewrite Step in After. exists storage;unfold Yep,Yl.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite Yo by(pose proof(w2n_lt h);lia);lia|rewrite Yo by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite Yo by(pose proof(w2n_lt h);lia);lia|rewrite Yo by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold Yn in H;rewrite Hp in H;injection H as<-;lia].
Qed.
End QcF2.
Module Q8N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qae QbO QbC Qa0 QaT Qau Qas Qcq Qaa QZ Qab QU QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 Qkp.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qp9 Q0I Q55.
Local Abbreviation price:= (Yfv "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import Q7u QcF2 Qdj Qc4.
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)m ->lower<=clock p ->caller_path price Yf4 p(Ydn false)m ->mapped first ->Yob start first bo arr ->Ylu bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->exists key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ YcK bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ Yl p tx 32=Word storage/\Yep p storage/\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Hp&Sender&Transfer).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M(Yac _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)as(G&C&storage&Sl&Rt&Order&_).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h&sk&hdr&tab&_&_&_&Ord&_) &_);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit&Q&L&Sc&Words).
destruct G as(h&os&fs&H&Al&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&Uq&Gr&B).
unfold Yn in H;rewrite Hp in H;injection H as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl alloc tx 32=Word(Yq q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydo alloc key q(Yq q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Bound).
rewrite<-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _(conj _ Order))))))).
- unfold Yl;rewrite Words;[exact Sl|rewrite Yo by(pose proof(w2n_lt key);lia);lia|rewrite Yo by(pose proof(w2n_lt key);lia);lia].
- unfold Yep,Yl;rewrite Words;[exact Rt|rewrite Yo by(pose proof(w2n_lt key);lia);lia|rewrite Yo by(pose proof(w2n_lt key);lia);lia].
Qed.
End Q8N.
Module QcF3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QN QJ QaT Qau Qas Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QHm Qiz QcEt QqP.
Lemma YhkG {F}(s t:state 64 F)bs pl rows n bo arr cells c:Ylu bo arr pl rows n bs cells s ->Ylu bo arr pl rows n bs cells t ->cells c ->YTF s t pl bo.
Proof.
intros((h&sk&block&tab&_&_&_&_& (_&_&_&Fields) &_) &Cats) ((h' &sk' &block' &tab' &_&_&_&_& (_&_&_&Fields') &_) &Cats')I.
destruct(Cats c I)as((_&_&_&_&_&H48&H56) &_).
destruct(Cats' c I)as((_&_&_&_&_&H48' &H56') &_).
split;intros off E;cbn[List.In]in E;destruct E as[<-|[<-|[]]].
- exact(eq_trans H48'(eq_sym H48)).
- exact(eq_trans H56'(eq_sym H56)).
- exact(eq_trans(proj2(proj2(Fields' 56 arr(or_introl eq_refl))))(eq_sym(proj2(proj2(Fields 56 arr(or_introl eq_refl)))))).
- exact(eq_trans(proj2(proj2(Fields' 64(n2w 0)(or_intror(or_introl eq_refl)))))(eq_sym(proj2(proj2(Fields 64(n2w 0)(or_intror(or_introl eq_refl))))))).
Qed.
Import QU6.
Local Example admission_sender_local:spine_slot Ye0(strlit "sender")Yf4=true.
Proof. vm_compute;reflexivity. Qed.
End QcF3.
Module QcF4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qe3 QQ QN QJ QaT Qau Qay Qas Qcq QZ Qab Qac QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QeB Qpd.
Import extra.
Import SiteTracker QbL.
Import QgF Qcc Qag Qez Qa7 QHm Qiz Qaw5 QYj QeB QcJ Qcg Qby QaE QeD Qt8.
Theorem YhkH {F}(pre e:state 64 F)p bs pl rows n bo arr tx log buf c dir floor:mapped pre ->reached Yaf pre p e ->installed_key_address e ->YKf pre bo arr(n2w 0) ->YbT pre bo arr pl rows n bs c ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Ya3 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor -> (forall off,List.In off[48;56] ->Yl e pl off=Yl pre pl off) -> (forall off,List.In off[56;64] ->Yl e bo off=Yl pre bo off) ->YKf e bo arr(n2w 0) /\YbT e bo arr pl rows n bs c.
Proof.
intros M Path(owner&Owner&Key)Out(Payload& (idx&Journal) &Ix&h0&d0&parts&records&zones&buf0&floor0&_&_&_&_&_&KeyEnd&_)J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0&PlLow&PlHigh&RowsLow&RowsHigh&P48&P56).
pose proof Group as(h&os&fs&Hp&_&Limit&_&TxFit&Bs&_);rewrite Bs in Owner;injection Owner as<-.
destruct Journal as(hp&sk&actual&block&old&_&K0&J0&Cap0&Low&Before&End&Gap&_&Bl).
rewrite J in J0;injection J0 as<-.
destruct Bl as(Bb&_&Sponge&_&_&Sep&_);rewrite B0 in Bb;injection Bb as<-.
destruct initialized_tail_checked as(_&_&_&_&_&SkClosed&_).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)by(exact(proj2(Yai _ _ SkClosed _ _ _ _(proj1 M)(eq_refl:keeps_key sk_key Ydx Yaf=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as<-.
destruct journal_globals_fixed as((_&Jclosed) & (_&Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yai _ _ Jclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ Cclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal_cap")Ydx Yaf=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))by(change(FLOOKUP(globals e)Ybv=Some(ValWord buf));rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _(proj1 M)(eq_refl:keeps_key Ybv YhP Yaf=true)Path));exact Buf).
destruct Out as(_hp&_sk&_block&_tab&_&_&_&_& (Bo&BoFit&_&Fields) &_).
assert(Fe:Yph e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj(ltac:(lia):w2n arr+128<=w2n h)Limit))|]].
intros off v I;destruct(Fields off v I)as(Small&Dom&Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto]. }
destruct(YeF9 e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab&R).
assert(JournalE:YFw e bo arr(n2w 0)).
{ exists h,(YD bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(Ycxf _ _ _ _ JournalE)|].
unshelve refine(YeFB e bs pl rows n bo arr tx log buf c dir floor Group Scan _(ex_intro _ _ JournalE)Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj(eq_trans(PlCells 48(or_introl eq_refl))P48) (eq_trans(PlCells 56(or_intror(or_introl eq_refl)))P56))))))).
Qed.
End QcF4.
Module QcF5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qcc Qvs QCt Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qiz Qas QaM QHm Qxa.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
End EnvironmentStage.
End QcF5.
Module QcF6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qab QT.
Open Scope N_scope.
Import Qat Qcc.
Import Qiz.
Import Qa8 Qau Qpv QbG QaT Q2B QBs Qb2L QYj.
Theorem YhkI {F}(s:state 64 F)bs pl rows n bo arr c:YbT s bo arr pl rows n bs c ->Yejt s bs(w2n bs+80).
Proof.
intros(_&_& (hp&log&buf&items&idx&_&_&_&_&_&_&Repr&Gr&_) &_)row tab I Slot.
destruct(YeF8 s bs _ _ row Repr I)as(item&Member& (_&Eq) &_).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base&_) &Apart).
assert(Sep:YU(n2w 88)(w2n bs+80-88)(Yq item)88).
{ apply Apart;[unfold YEo,YbC;do 5 right;auto|left;auto]. }
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End QcF6.
Module QcF7.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qcc Qbl QR4 QcF6 Qb2L QpL QTR QcA Qau QbO Qbh QdQ Qpv Qiz Qae QJ Qan.
Open Scope N_scope.
Theorem YhkJ {F}(e site:state 64 F)bs pl rows n bo arr ws prop:YbT e bo arr pl rows n bs ws ->w2n YG<=w2n bs ->YemM e site -> (forall h a,Yn e h ->w2n YG<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->YuN e bs prop ->YuN site bs prop.
Proof.
intros Cat Low((hp&top&He&Ht&Cap) &Reach&Dom&Byte&Globals)Words Sep.
pose proof(YhkI e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_&_& (h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_) &_).
unfold Yn in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(YaV site bs)(block_rows++[YaJ])items).
{ refine(ProofBatch0075.QTR.Yedj e site bs hp items ltac:(lia)Dom _ Bind).
intros a[Lo Hi];apply(Words hp a He);lia. }
assert(G:Yd6 site hp(YEo bs pl rows n log bo arr buf)items).
{ apply(Yyc e site hp hp _ items Group(N.le_refl _)Dom Byte).
intros item b len a I Seg[Left Right].
pose proof(Ydo e hp item b len(proj1(proj1 Group item I))Seg)as Span.
pose proof(Yeju e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(Yvu site last hp bs _ xs items Slots Bt Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
End QcF7.
Module QcF8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qcq Qhj Qdl QaC Qat Qau QbG Qa0 Qbh Qas QcP Qae Qbl QaT.
Open Scope N_scope.
Import QIE QcA Qay Qa8 QjC QHq.
Import List.
Import ListNotations.
Definition YhkK {F}(s:state 64 F)bs arr:=forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->YehU(YD bs)arr(old++fresh).
Theorem YhkL {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcK bs pl rows n bo arr ts log buf reg s ->reg(YD bs)(w2n bo-w2n(YD bs)) ->reg bo(Ydl bo arr) ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr ->YhkK s bs arr.
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)Gap Rec Lo Hi tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as<-.
destruct(YqU s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_&_&St&_).
unfold YV,YIm,Ytf in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Ydl in*;lia.
Qed.
Theorem YhkM {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:Ya3 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) -> (forall hp old fresh,List.Forall2(YaV e bs)(block_rows++[YaJ])old ->List.Forall2(YaV e tx)tx_rows fresh ->Yd6 e hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->YehU base arr(old++fresh)) ->Yn e fence ->88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->forall msg first,YN6 site msg fence first ->YaW site bs tx msg fence first(YNh(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\Yeia site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first(top&warm&Top&Al&Lim&Room&Before&End&Rows&Pair&Distinct&Low).
exact(Yeib e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.
Definition YhkN {F}(e:state 64 F)bs pl rows n bo arr base:=forall tx log buf,Ya3 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->forall hp old fresh,List.Forall2(YaV e bs)(block_rows++[YaJ])old ->List.Forall2(YaV e tx)tx_rows fresh ->Yd6 e hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->YehU base arr(old++fresh).
Lemma YhkO {F}(e:state 64 F)bs pl rows n bo arr:YhkK e bs arr ->YhkN e bs pl rows n bo arr(YD bs).
Proof.
intros Gap tx log buf(h&old&fresh&H&_&_&_&_&_&Name&_)hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End QcF8.
Module QcF9.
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
Import QJ Qan QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ Qoy Qan QIm QlD Qae Qat Qb14 Qiz Qa5 Qb1J QEm QRK QaM.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YC(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab).
Definition warming_key_count {F}(a:state 64 F):=exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a/\warming_listed_rows a.
Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YC(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YMj 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)).
Example ordinary_message_cuts:first_before Ymc YnP(Ydn false)=Some Ykj/\ first_before Ye0 Ymc(Ydn false)=Some Yen.
Proof. vm_compute;split;reflexivity. Qed.
Import QBs QHq Qb3I QR4 Qb3H Qnh QZ Qaa.
Import Parameters.
Definition YhkP {F}(e:state 64 F)lower:=forall a,caller_path Ymc Ykj a Yen e ->lower<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yl e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0).
Theorem YhkQ {F}(e site:state 64 F)msg first fence:Yn e fence ->YN6 site msg fence first ->YejT site msg(YemI e) ->Yl site msg 24=Word(n2w 0) ->warming_origin e site msg -> (forall a,caller_path Ymc Ykj a Yen e ->clock site<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yl e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0)) -> (forall a u,caller_path Ymc Ykj a Yen e ->Yn a msg -> (forall h,Yn e h ->w2n h<=w2n msg) ->reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->YejI u(clock site)(fence+n2w 152)%w) ->Yhv site msg fence.
Proof.
intros Hp(top&warm&_&_&High&_&Fit&End&_) (key&K&_&_&Value)Zero(a&Path&Visit&M&Ha&Limit&Order&Header&Older&_)Count Read.
rewrite Zero in K;injection K as<-.
destruct(Count a Path(Yay _ _ _ _ Visit)Value)as(te&Hte&Floor&Named&Below&Z).
unfold Yn in Hte,Hp;rewrite Hp in Hte;injection Hte as<-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8(Word fence)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(YemB a sn s1 msg tab M Ha Limit At Edge Htab)fence Named).
- unfold Yl in*;apply eq_trans with(memory a(fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite Yo|rewrite Yo|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];change(dimword 64)with 18446744073709551616 in*;change scratchStart with 2952790016 in*;lia.
Qed.
End QcF9.
Module QcFA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb2B Qcq Qdl QaC Qat Qau QbG Qa0 Qbh Qas QbU QcP Qae QbO QUf Qbl Qad QaT.
Open Scope N_scope.
Import QHq.
Theorem YhkR {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm(extra:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Ya3 e bs pl rows n bo arr tx log builder -> (forall hp old fresh,Yn e hp ->List.Forall2(YaV e bs)(block_rows++[YaJ])old ->List.Forall2(YaV e tx)tx_rows fresh ->Yd6 e hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall r,List.In r(old++fresh) ->Yav extra r) ->Yn e fence ->Yn site top ->aligned 3 top ->w2n top<=w2n Yy -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n fence) ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->List.Forall2(YaV site msg)message_access_rows warm ->Yd6 site top(fun _ _=>False)warm ->List.NoDup(map Yq warm) -> (forall r,List.In r warm ->w2n first<=w2n(Yq r)) ->YaW site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ Yeia site bs tx fence.
Proof.
intros builder(h&old&fresh&H&A&L&Before&End&B&T&Bl&Tr&ND&G&Bounds)Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
assert(Cells:forall item b len a,List.In item(old++fresh) ->YV item b len ->YC b len a ->memory site a=memory e a).
{ intros item b len a In Seg[Lo Up];destruct(proj1 G item In)as(Ready&Apart).
destruct(Ydo e h item b len Ready Seg)as(Begin&Stop).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]).
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in*;destruct Prefix;apply Keep;lia. }
destruct(Ye9v e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G(N.le_refl _)ltac:(pose proof(w2n_lt h);lia)ltac:(pose proof(w2n_lt h);lia)Dom Byte ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])Cells)as(BlS&TrS&Old).
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:Yd6 site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size[Reg|Ex]Seg;[exact(proj2(proj1 Old item I)b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(YeiZ site h first top extended(old++fresh)warm Protected ND(fun b len O=>proj2(proj2(Range b len O)))ltac:(lia)ltac:(lia)Warm Unique Low)as(Full&Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R&Apart);split;[exact R|].
intros b len d size[[O|New]|Rec]Sg;apply(Apart b len d size);try exact Sg;unfold Yaj,extended;tauto.
- intros b len[[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len(or_intror Rec))];try lia.
Qed.
End QcFA.
Module QcFB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qdl QaC Qau Qas Qae QaT.
Open Scope N_scope.
Import QIE QHq QcFA.
Theorem YhkS {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:YcK bs pl rows n bo arr tx log buf extra e ->Yn e fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YN6 site msg fence first ->YaW site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len) /\Yeia site bs tx fence.
Proof.
intros(Group&Bounds&Sep)Fence D B Bs Ts Keep(top&warm&Top&Al&Max&Start&Msg&Fit&Bind&Warm&Unique&Low).
exact(YhkR e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep Fence Top Al Max(Bounds fence Fence)Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.
Import QR4 Qb3H QlD Qb34 QU QU6 QZ Qd6.
Theorem YhkT {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:YcK bs pl rows n bo arr tx log buf extra e ->Yn e fence ->Ya e(strlit "sender")sender ->Yca 20 extra sender ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YN6 site msg fence first ->warming_origin e site msg ->let regions:=fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in Yl site msg 16=Word sender/\Yca 20 regions sender/\YaW site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender(Fit&Cover)D B Bs Ts Keep Tables(a&Path&_&M&Ha&Limit&_&Header&_)regions.
split.
- refine(YemC a site msg sender M Ha Limit _ Header).
unfold Ya;rewrite(Yyx _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(YhkS e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End QcFB.
Module QcFC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcc QKM Qe3 Qc4 Qcq Qas QG QN QT QJ QQ Qai Qoy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Y1B {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(YTx system)s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->YbT s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YTx system)s(Ydn system)mid/\ YbT mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya3 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeAO start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeDu start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
End QcFC.
Module QcFD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qas Qcq QZ Qab QU QcX QaP.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 Qkp QHm Qiz Qp9 Q55 QU6.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm QgF Qbg QaW QXx QcEh QcF1 Q8N QVw Qag Qez Qa7 QRK QHm QcEt QbXX Qd3 Qgu QqP QbXr QU6 QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qcc QZ Qab Qoy Qiz QPo Qcq Qas Qe3 QaM.
Import Parameters.
Import Qcc Qe3 Qc4 Qcq Qas Qak QG QN QT QJ Qaf QQ QY Qai Qoy QcF3 QHm QcFC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot Ye0(strlit "sender")Yf4=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YUr {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->lower<=clock mid -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells s ->Ylu bo arr pl rows n bs cells mid/\YeYP bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0&H0)Low(Out&Cat).
assert(At2:reached QG.entry_call start(Seq Qc4.fresh_tx_call(Ydn false))s)by exact At.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_& (idx&h&key&log&hdr&tab&_&_&_&_&Klo&Before&End&_) &_).
assert(Bo:88<=w2n bo)by lia.
pose proof(Ycy8 start s mid lower bo arr(n2w 0)M B Site U P ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(YeAO start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(Y1B start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))as(tx&log0&buf&dir&floor&_&_&_&Fl&Buf&Al&Tx&Group&Scan&_).
exists tx,log0,buf,dir,floor;auto 8.
Qed.
  Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcK bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage e/\ Ya e(strlit "sender")key/\ (Yif start pl ->Ybd start pl ->YTF pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4)by(vm_compute;reflexivity).
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Tail Cut BoP Jp ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Code Fit Q Sender Order(conj L(conj Cs(conj Sl Rt))))as((Le&Ce&Ee) &Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12(split;[assumption|]).
split;[unfold Ya;rewrite(Yyx _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(YhkC pre m e pl bo(YhkG pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(YhkC m p e pl bo).
- exact(YgOE input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia)Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&entryLog&Before&EndLog&Names).
destruct(Names _ _(reached_root _ _))as(_&_&Named).
destruct(Yo1 input ctxt s0 k out _ p D Ro Site)as(owner&Owner&Key).
pose proof L as((_&_&_&_&_&_&_&_&BsP&_) &_).
rewrite BsP in Owner;injection Owner as<-;rewrite Key in Named;injection Named as<-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia)Arr).
Qed.
End QcFD.
Module QcFE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB QQ QN QJ QaT Qau Qat Qay Qas Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa8.
Import QhV QauV QqP Qbb QJC.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q5r QVw Qb2h Qb2s Qb2r Qb2q QUb QcDA.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation layout:=(YcK bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma YhkU(s t:state 64 F)key:layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n addr)52 ->YEg s tx key ->YEg t tx key.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=Ynx(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YehH;[exact Al|pose proof(w2n_lt hp);lia]).
refine(YelK s t tx key ltac:(rewrite Gl;reflexivity)Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(YelP bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b&len&Owner&Lo&End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(_&Away).
specialize(Away addr 64 b len(active_key_region bs pl rows count bo arr tx log builder)Seg).
unfold YU in Away;lia.
Qed.
Theorem YhkV(s t:state 64 F)key rv:mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->YEg s tx key ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YEg t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(YeBQ s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- refine(YelK s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(Yekq s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(YhkU s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(Yhhg bs pl rows count bo arr tx log buf extra u mid key(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Q Su)as Sm.
refine(YelK mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
End QcFE.
Module QcFF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qah QQ QG QN QJ QY QbO QbG QaT Qau Qat Qay Qas Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QUb.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q55 Q7u.
Import extra.
Import Qb2o Qb2y Q5r Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2s Qb2r Qb2q QcFE QqP QhV Qun.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YQt allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhkW input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YEg u tx key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 key ->w2n tx<=w2n key ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(YEg(Yj v)tx key);rewrite Fr;exact W]. }
assert(Calls:YlE checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yj z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key D Out Inner Cell Buf Early End L Scan Exec)as(Lz&Cz&_);refine(conj Lz(conj Cz _)).
destruct(Yo1 input ctxt s0 k out(Yh guestFn_get_code)en D Out Inner)as(block&Name&Key).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&_) &Ext&_).
rewrite Bs in Name;injection Name as<-.
pose proof(Ywd input ctxt s0 k out(Yh guestFn_get_code)en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply YehH;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(YhkV bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key ltac:(lia)ltac:(lia)Q W Exec).
left;split;[apply active_key_region|lia].
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&Ts&Blk&Tr&Unique&Gr&Range) &Ext&_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YelK en z tx key ltac:(rewrite Ts,Tz;reflexivity)Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply YehH;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(YelP bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b&len&Owner&Lo&Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q&I&Bytes&Seg)]];try lia.
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydo en hp q b len Ready Seg)as(B&EndB).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);refine(conj Lz(conj Cz _)).
refine(YelK en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame(Yj t)t eq_refl).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yj s)eq_refl Initial)).
intros p Sp;apply Ydrb;exact(Ycqw checked_account_tail s pair p Sp).
Qed.
End QcFF.
Module QcFG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QhG Qhp QcY Qan Qah Qai QQ QG QN QJ Qaf QY QbO QbG QaT Qau Qat Qay Qas Qab QU Qac QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qb2s Qb2r Qb2q Qag QGh Qj9 Qava QeF QaV QT QJz.
Theorem YhkX input ctxt s0 k en last lower bs pl rows n bo arr tx log buf(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->YEg en tx key ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YEg last tx key.
Proof.
intros D start At Nib NB SB Extra U P((hp&old&fresh&Ptr&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds) &Ext&Apart)Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YelK en last tx key _ Dom Byte _ S).
- exact(Yap(strlit "ts")Yrx(proj1 witness_ts_check) (after_block_read,en)Code(proj2 witness_ts_check)_ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(YelP bs pl rows n bo arr tx log buf extra en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Block Tx Gr)as(b&len&Owner&Lo&End).
apply(YkF en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x/\w2n YG<=w2n x/\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q&I&_&Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydo en hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit(proj2(proj2 Range))Nib(proj1 Range)(proj1(proj2 Range))U P Run Cut).
Qed.
Import Qb2n QaD QaY Qjb.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YhkY input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->query_owned extra key ->Ya s(strlit "addr")key ->(YEg s tx key \/exists h,aligned 3 key/\w2n h<=w2n key/\Yel9 s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YEg t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp&old&fresh&_&_&_&_&_&_&Ts&_) &_).
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
assert(Su:YEg u tx key).
{ destruct Initial as[Marked|(h&Al&Low&Rows)].
- exact(YelL s u tx key Ms A Marked Mark).
- exact(YelI s u tx key h Ms A Al(proj1 Q)Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu&Cu&_).
assert(Au:Ya u(strlit "addr")key)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached optional s(YnI optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark Ms)as Mu.
destruct(Yd3N _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- change(YEg(Yj t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
assert(Sm:YEg m tx key)by(change(YEg(Yj m)tx key);rewrite Frame;exact Su).
assert(Lm:YcK bs pl rows n bo arr tx log buf extra m)by(change(YcK bs pl rows n bo arr tx log buf extra(Yj m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(YelL m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz&Cz&_).
assert(Az:Ya z(strlit "addr")key)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqm _ _ _ _ key v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+change(YEg(Yj t)tx key);rewrite Final,Same;exact Sz.
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
assert(Le:YcK bs pl rows n bo arr tx log buf extra en)by(change(YcK bs pl rows n bo arr tx log buf extra(Yj en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:YEg en tx key)by(change(YEg(Yj en)tx key);rewrite Entry;exact Sz).
pose proof(YelQ bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf&_).
assert(Lb:YcK bs pl rows n bo arr tx log buf extra before)by(change(YcK bs pl rows n bo arr tx log buf extra(Yj before));rewrite Exit;exact Lf).
assert(Sb:YEg before tx key)by(change(YEg(Yj before)tx key);rewrite Exit;exact Sf).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(YEg(Yj t)tx key);rewrite Final,Last.
refine(YhkX input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v D(reached_trans _ _ _ _ _ _ At Visit)_ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YefD Visit));exact Nib.
Qed.
End QcFG.
Module QcFH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QbO QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QJz QwH QtL Qfn Qbs Qaw QT QhJ QaD QbB.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcFG Qb2s Qb2r Qb2q Qb2n.
Theorem YhkZ input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr -> (YEg s tx addr \/exists h,aligned 3 addr/\w2n h<=w2n addr/\Yel9 s tx h) ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YEg t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcK(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwS in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(YhkY input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
change(YEg(Yj t)tx addr);rewrite Result.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Sz].
assert(E:reached QG.entry_call start YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
refine(YelK b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(YelP bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x CellX hp old fresh Ptr Block Tx Gr)as(base&len&Owner&Lo&EndX).
destruct Owner as[(-> & ->)|[Ereg|(q&I&_&Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(Ydo b hp q base len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia.
Qed.
Theorem Yhka input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr h rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->aligned 3 addr ->w2n h<=w2n addr ->Yel9 s tx h ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YEg t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(YhkZ input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
Qed.
End QcFH.
Module QcFI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QUb.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q55 Q7u Q0H Qfn Q9J QSQ Qbw QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match Yekl with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye8N:Yekl=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YelE:prefix_target(Yfv "acct")[strlit "sender"]check=Some Yekl/\ arithmetic_prefix(Yfv "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2n Qb2q QcFH.
Theorem Yhkb input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 s tx h ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YEg next tx key/\ YcK bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YelE as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye8N in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yel9 en tx h).
{ apply(YelA s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhka input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcFI.
Module QcFJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qai QG QN QJ Qaf QY QaT Qau Qay Qas Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q55 Q7u.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z QIm.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb30 QcEv QcEx QVw QcEt QcEy QcFF QcFI Qb2q Qb2n.
Theorem Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 p tx h ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->exists bound,child_run Yf4 p YtI bound/\caller_path Ye0 Yen e YtI bound/\ Ya bound(strlit "sender")key/\YEg bound tx key/\ YcK bs pl rows n bo arr tx log buf regions bound/\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
destruct(YRu Ye0 Yen e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaew YtI eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb30.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb30.Yele p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(Yhkb input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P(reached_trans _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce)as(next&last&Visit&End&Final&Send&Sm&Lm&Cm).
pose proof Empty as(_&Htx&_).
destruct(YhkW input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Sm)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(YEg(Yj z)tx key);rewrite Final;exact Sz|].
split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
Qed.
End QcFJ.
Module QcFK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Q0I Q8l Q55 QU6 Q7u Q9J Qbw.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z QIm Qb30 QxO.
Local Abbreviation mark:=(Yfv "acct").
Definition second_account_site:=match first_before mark Ye0 YtI with Some q=>q|None=>Skip end.
Import Qb33 Qb32 QVw Qdj QcEt QcFH Qb2r Qb2q.
Theorem Yhkd input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YEg p tx key ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\YEg bound tx key/\ (forall storage,w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
destruct ProofBatch0076.Qb33.shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(MarkEn:YEg en tx key).
{ change(YEg s tx key);refine(YelK p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(YhkZ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name(or_introl MarkEn)Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QcFK.
Module QcFL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB QN QJ QbO QbG QaT Qau Qat Qas Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa8.
Import QqP Qbb QJC.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q5r Qb2s Qb2r Qb2t QUb Qb2u Qb2v.
Lemma Yhke {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:YcK bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall x,w2n bs<=w2n x ->memory t x=memory s x) ->YelZ live s tx key ->YelZ live t tx key.
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=Ynx(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YehH;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,YelN bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydo s hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
destruct live.
- exact(YelX bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(YelK s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(YelP bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End QcFL.
Module QcFM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB QQ QN QJ QbC QaT Qau Qat Qas Qaa QZ Qab QU QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa8.
Import QqP Qbb QJC.
Import panLang.
Import QT Qcw.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q5r Qb2s QatE QdN Qe2 QaMW Qb2t QaMY Qpc.
Lemma Yhkf {F}(s:state 64 F)hp item ks ns key(extra:word 64->N->Prop):YaD s hp item ->Yau item=20 ->table_stride item=24 ->Yav extra item ->query_owned extra key ->Ye7f s(Yq item)ks(n2w 24)ns(n2w 1)key -> ~Ye7e(Yq item)ks(n2w 24)ns(n2w 1)key(Yb1 ns(n2w 1)(n2w 8)).
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&Shape)Size Str Apart[Fit Query]V.
set(a:=table_arrays_at item)in*;set(cap:=Yc5 a)in*.
assert(Ix:1<=cap)by(unfold cap,Yc5;lia).
assert(L:exists pos,YdQ s(Yq item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (Lo&Room&Lim) &KL&KN&_&_&_&_& [_ K] & [_ N] &_).
destruct V as(_&_& [_ K'] & [_ N'] &_);rewrite K in K';injection K' as<-;rewrite N in N';injection N' as<-.
set(ns:=array_nodes a)in*.
assert(At8:w2n(Yb1 ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(Ysb ns(n2w 1)(n2w 8)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off&Off&Header)|[Tag|(j&J& [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,Yo in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(Ysb ns(n2w 1)(n2w 24)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(YbmH(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia)Ix ltac:(pose proof(w2n_lt ns);lia))as(_&Words).
assert(Q:YcM(array_keys a+n2w 1*n2w 24)%w 20(Yb1 ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold YcN3;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:YcM key 20(Yb1 ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b&len&R&Low&High).
assert(Seg:YV item ns((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold YU in Apart;lia.
Qed.
Theorem Yhkg {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra tab key value ret:YcK bs pl rows count bo arr tx log buf extra s ->Y6I s tx key ->Yl s tx 16=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y6I t tx key.
Proof.
intros Group((Ts&r&rk&rn&Read&View&Lane) &o&ok&onode&Over&Ov)Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as<-.
pose proof Group as((hp&old&fresh&Ptr&A&Limit&BsFit&TxFit&Bs&Ts' &Block&Tx&Unique&Gr&Range) &Ext&Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(Ybq s tx _ fresh row Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yl s tx 16=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~Ye7e tab ok(n2w 24)onode(n2w 1)key(Yb1 onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(Yhkf s hp item ok onode key extra(proj1(proj1 Gr item I))Size Str(Apart hp old fresh Ptr Block Tx Gr item I)Q Ov). }
destruct(YelT bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run r rk rn Read View)as(Keep&Header).
set(accept:=fun(base idx:word 64)=>base=onode/\idx=n2w 1).
destruct(YcN9 s t tab key(Word value)ret accept M T K V(Ye7g s tab ok(n2w 24)onode(n2w 1)key accept Ov(conj eq_refl eq_refl))Run)as(G&base&idx& (-> & ->) &Value&Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(Ye7h s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(Ye7h s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End QcFM.
Module QcFN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit Qa0 Qae Qaa QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QcEk QkY QJC QT Qe3 Qab QJ QU Qay QaT Qac Qb2t QcFM Qb2u Qb2r Qb2s Qb2q QUb.
Theorem Yhkh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YEg s tx key \/Y6I s tx key) ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y6I t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit&Cover).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0w(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=Ynx(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply YehH;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,YelN bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(YelY bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia)Above x Geo);apply Write;assumption. }
change(Y6I(Yj t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(YelU bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
refine(YelK s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(YelP bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Ticket R O Vw x X).
- refine(Yhkg en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
exact(YelX bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia)Ticket G Dom Byte PeerKeep Present).
Qed.
End QcFN.
Module QcFO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ Qay QaT QDH Qa0 QaA.
Import extra.
Import QcFN Qb2t Qb2q.
Theorem Yhki {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YEg s tx key \/Y6I s tx key) ->query_owned extra key ->evaluate(YFd TransactionWrite expr out,s)=(None,t) ->Y6I t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YFe TransactionWrite)=Some(ValWord tab))by(exact(YDf s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFe TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
exact(Yhkh en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End QcFO.
Module QcFP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 QaT Qbl Qce.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM Qax QSv QDH Qaar Qbc QbB QhJ QaY QaD QbPu.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,Yj t=Yj s ->Pre s ->Pre t.
Hypothesis Data:Yd3E P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YFd TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YFd TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:Yj t=Yj s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma Yhkj s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAB(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd3K s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YaE(YFd TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Ykd _ _ _ _ End))(First en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem Yhkk s t val ret:mapped s ->Pre s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yhkj s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Write);exact A).
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Ykd _ _ _ _ End)).
destruct(Yq9 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3J b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0091.QbPu.Yg1q P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QcFP.
Module QcFQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0 QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ QU Qay QaT QDH QaD Qa0.
Import extra.
Import QcEn Q8l Q1F Qdj Qaar Qaj Qaan QSv QaD QcG QhJ QcEo QcFO QcFP Qb2u Qb2t Qb2q QUb.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv:= (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage(F:=F)).
Local Abbreviation status s:= (YEg s tx key \/Y6I s tx key).
Theorem Yhkl(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Y6I t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u/\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\ inv v/\Y6I v tx key).
assert(PreFrame:forall u v,Yj v=Yj u ->Pre u ->Pre v).
{ intros u v Frame[I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(Yj v));rewrite Frame;exact S. }
assert(Data:Yd3E Post).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u/\Y6I u tx key).
{ intros u(v&Mv&D&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,Yep,Yl;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_) &Ext&_).
refine(YelX bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia)_ ltac:(rewrite Gl;reflexivity)Dom Byte _ W).
- apply YehH;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->evaluate(YFd TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu((Lu&Cu&J&Cap&Sl&Rt) &S)A V Write.
pose proof(Yhki u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
exists v;split;[exact(YI _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,Yep;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(Yhkk Pre Post key PreFrame Data _ _ Write s t val ret M(conj Inv Status)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I&Present).
exact(Write u v e1 e2 value Mu(conj I(or_intror Present))A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Align&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y3u u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRv u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);exact(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Theorem Yhkm(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxN,s)=(Some(panSem.Return ret),t) ->Y6I t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAB(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3K s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(Yj en));rewrite Entry;exact Status).
pose proof(Yhkl en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv)StatE A V Body)as Present.
pose proof(eq_trans(Ykd _ _ _ _ End)Exit)as Last.
change(Y6I(Yj t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End QcFQ.
Module QcFR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Qbj QT.
Import QaM QwH ProtectedGlobal Qak QEm.
Import QHm Qiz Qfn Q9J Qbw.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qaan QbXS QxO Qbs QVw Qb32 QcEi Qb2V QcFH Qb2t Qb2v.
Theorem Yhkn input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrG balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->regions key 24 ->aligned 3 key ->YelZ live s tx key ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(YrG balance)s YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcK bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ YelZ live mid tx key/\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrG balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(PhaseZ:YelZ live z tx key).
{ destruct live.
- pose proof Layout as((hp&os&fs&Ptr&A&Hi&_) &_).
destruct(YekG en z value key hp(fun _=>True) (path_mapped _ _ _ _ Ms Enter)Name Ptr A Hi(YelS en tx key(fun _=>True)Phase)Get)as(_&Words&_).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
pose proof Layout as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
apply(Yela en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence)Dom Byte(fun x Top=>Words x Logic.I Top)Phase).
- exact(YhkZ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name(or_introl Phase)Get ltac:(lia)). }
assert(Amount:YgO1 b balance).
{ intros Bal x X;apply(YgO4 start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhk7 _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y18 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+exact(Yela b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity)Dm Be Old PhaseZ).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yekw bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcFR.
Module QcFS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qbs QVw QbXr Qun QcFQ Qb2v Qb2t Qb2q QcFR.
Theorem Yhko input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->YelZ live s tx key ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y6I t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhkn input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&PhaseM&A& (copied&V) &Root).
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Ywd input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:YEg mid tx key \/Y6I mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(Yhkm bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Own AlignKey KeyLow Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))Status A V Commit)as Present.
change(Y6I(Yj t)tx key);rewrite Exit;exact Present.
Qed.
End QcFS.
Module QcFT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Q8l Q55 QU6 Qbo Q7u QaV.
Import extra.
Import Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2z Qb2j QIm Qbs QbXr Qdj QcEp Qb33 QRA Qs6 Qey QcV QVw Qb2y QcEq QSv Qb2v QcFL QcFS Qb2q.
Definition Yhkp(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition Yhkq:=Seq(YAB(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip Yen).
Local Abbreviation cut:= (before_mark Yhkp Yqg).
Local Definition allowed f:=bool_decide(f=strlit "increment_nonce") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Example balance_cut:first_before Yhkp Ye0 Yqg=Some Yhkq/\ spine_slot Yhkp(strlit "sender")Yqg=true/\ checked_frame_control YQt allowed cut=true/\(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true/\ allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhkr input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Yhkp Yhkq e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YEg s tx key ->inv e/\exists live,YelZ live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,YelZ live v tx key).
assert(Own:regions key 24)by(right;auto).
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|destruct Wu as(live&Phase);exists live;change(YelZ live(Yj v)tx key);rewrite Fr;exact Phase]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j Yhkp Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2(proj2(proj2 balance_cut))))At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Inner Bo(proj1(Names _ _ Inner))SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live&Phase);exists true.
refine(Yhko input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+apply bool_decide_spec in N;exact(Edit N).
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split.
2:{ destruct Wu as(live&W);exists live.
pose proof L as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
exact(Yhke en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)ltac:(rewrite Ts,Tz;reflexivity)Dom Byte High W). }
exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split.
2:{ destruct Wu as(live&W);exists live;pose proof L as((hp&os&fs&Hp&_) &_).
refine(Yela en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity)Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1(proj2(proj2 balance_cut)))s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init(ex_intro _ false StartW)))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
End QcFT.
Module QcFU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Q55 QU6 Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import Qb2j QIm Qbs QbXr Qb33 QRA Qs6 QVw QbXR QcEq QSv QcFS Qb2t Qb2q QcFT QaA Qdm.
Local Abbreviation Yahy:= (YAB(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma Yhks {F}(s e:state 64 F):caller_path Ye0 Yen e Yhkq s ->exists z,evaluate(Yahy,s)=(None,z) /\Yj z=Yj e/\clock z=clock e.
Proof.
intros Path;destruct(YAD _ _ _ _ _ Path)as(z&Run&Fr).
destruct(YAa _ _ _ _ _ Path)as(z' &Run' &E);rewrite Run in Run';injection Run' as<-.
change(evaluate(Seq Yahy(Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yahy,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exists last;auto.
Qed.
Theorem Yhkt input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YEg s tx key ->Y6I e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(Yw0 Yhkp Ye0 _ _ _ _ _ Path(proj1 balance_cut))as(u&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(Yhkr input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Head ltac:(lia)Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)as((L&Scan&Empty) &live&Phase).
destruct(Yhks u e Tail)as(z&Call&Frame&Cl).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&val&fin&Args&Look&Body&_&Exit).
assert(Entry:QJ.entry_call u(strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")]pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply Ykz;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head(proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key(proj1 Mu)eq_refl Su Entry)as(-> &Name).
set(en:=set_locals ls(dec_clock u))in*.
assert(Esite:reached Yf4 price(YrG true)en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Visit);lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(Yhko input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Esite Bo(proj1(Names _ _ Esite))ltac:(intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty(or_intror(conj eq_refl eq_refl))AlignKey KeyLo Phase Body Cf)as Present.
change(Y6I(Yj e)tx key);rewrite<-Frame,Exit;exact Present.
Qed.
End QcFU.
Module QcFV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QJ QY QaT Qau Qas Qcq QZ Qab Qac QcX QaP.
Import panLang.
Import QT QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 Qkp QHm Qiz Qp9 Qpd Q55.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm QgF Qbg QaW QXx QcEh QVw QRK QHm QcF4.
Import QcEt Qd3 Qgu QqP QG QJ QT QQ Qac QY Qah Qai Qak QbY Qc4 Qcc Qpd QZ Qab Qoy Qiz Qcq Qas Qe3 QaM.
Import Parameters.
Import Qcc Qe3 Qc4 Qcq Qas Qak QG QT QJ QQ Qac QY Qai Qoy QHm QcFD.
Open Scope N_scope.
  Theorem Yhku input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcK bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage e/\ (Yif start pl ->Ybd start pl ->YTF pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_&Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.
Theorem Yhkv input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcK bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(Yhku input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.
Theorem Yhkw input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) -> (forall off,List.In off[48;56] ->Yl e pl off=Yl pre pl off) -> (forall off,List.In off[56;64] ->Yl e bo off=Yl pre bo off) ->Ylu bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(Yhkv input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(FromPre:reached Yaf pre(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4)by(vm_compute;reflexivity).
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(Yo1 input ctxt s0 k out Yen e D Ro(reached_trans _ _ _ _ _ _ Site(cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output&Prior).
assert(Each:forall c,cells c ->YKf e bo arr(n2w 0) /\YbT e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Lo&Hi&Fl&_&_&_&L&Scan&_).
exact(YhkH pre e Yen bs pl rows n bo arr tx log buf c dir floor(path_mapped _ _ _ _ M Root)AtE Sk Output(Prior c InC)J B Al Lo Hi Fl(proj1 L)Scan PlCells BoCells). }
destruct Cells as(c&C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.
Theorem Yhkx input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Yif start pl ->Ybd start pl ->Ylu bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c&InC).
destruct(Yhku input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&_&_&_&_&_&_&_&_&_&_&_&_&Words).
destruct(Words Digit Nib)as(Pl&Bo).
exact(Yhkw input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End QcFV.
Module QcFW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qe3 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qas Qcq QZ Qab QU QcX QaP.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 Qkp QHm Qiz Qp9 Q55.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm Qb33 QgF Qbg QaW QXx QcEh Q8N Qag Qez Qa7 QRK QHm QqP QbXr Qb2n QcFJ QcFK Qb2q QcFU Qb2t QcEq QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qcc QZ Qab Qoy Qiz Qcq Qas Qe3 QaM.
Import Parameters.
Import Qcc Qe3 Qc4 Qcq Qas Qak QG QN QT QJ Qaf QQ QY Qai Qoy QHm QcFD QcFC.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhky input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylu bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists out p q tx log buf dir floor key,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in reached QG.entry_call start Yas out/\reached Yas out Yf4 p/\ reached Yf4 p Yqg q/\caller_path Ye0 Yen e Yqg q/\ aligned 3 key/\w2n tx+72<=w2n key/\Ya q(strlit "sender")key/\ YcK bs pl rows n bo arr tx log buf regions q/\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor/\ YEg q tx key/\Y6I e tx key/\ YcK bs pl rows n bo arr tx log buf regions e/\w2n YG<=w2n bs/\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4)by(vm_compute;reflexivity).
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YelD input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(Yhkd input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Mb)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
pose proof(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal. }
destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5(split;[assumption|]);split;[lia|];do 4(split;[assumption|]).
split;[exact(Yhkt input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq))Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order(conj Lq(conj Cq Eq)))).
Qed.
End QcFW.
Module QcFX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QR4 Q54 Qvz QhX Qcq Qas Qe3 Qcc Qan Qae QJ Qb2 QT QQ QlD QHq.
Open Scope N_scope.
  Theorem Yhkz {F}(e site:state 64 F)bo arr pl rows n bs ws tx log buf dir floor fence(msg first:word 64):mapped e ->YemM e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya3 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yn e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YN6 site msg fence first ->Ya3 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me((eh&top&He&Ht&Span) &ToSite&Dom&Byte&Globals)Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as<-.
destruct WT as(h&warm&Ptr&Al&_).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as<-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k[<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In Yhh];tauto. }
split.
- exact(Yd3P e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep).
- apply(YehE e site bs pl rows n bo arr tx log buf ws dir floor eh h(w2n eh)Me Group(YeDT e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))Bs ltac:(lia)He Ht Al Span Dom Byte Keep Names).
Qed.
End QcFX.
Module QcFY.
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
Import QG QJ QQ QaX QU QN QT Qad Qac QY QaJ Qoy Qan QIm Qb2M Qb2V Qb2U QlD Qb2K Qae Qb2e Q6C Qb14 Qkp Qiz Qbj Qa5 Qb1J QEm QRK QaM Qb2L Qai Qb2f Qlu QBs Qb2g Qb34 Qyo Qag QHq Qb3I Qb3H QR4 QbKx Qhv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells(watch:state 64 F->word 64->Prop):let inv:=Ylu bo arr pl rows n bs cells(F:=F)in(forall e h,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->inv e ->Yn e h ->forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)mid ->lower<=clock site ->caller_path YnP YcQ site(Ydn false)mid -> (exists c,cells c) ->w2n YG<=w2n pl ->w2n bs<=w2n bo -> (forall e,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->inv e/\Yejt e bs(w2n YG)) -> (forall e a mv,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->(forall h,Yn e h ->w2n h<=w2n mv) ->warming_key_count a/\warming_row_inputs a) -> (forall e a u mv,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->Yn a mv ->(forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\YekB u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->YekB u key(fun y=>y=x)) -> (forall msg,Ya site(strlit "m")msg ->YbV site msg 152/\YbV site msg 160) /\inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)mid/\lower<=clock e/\ YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(Yw0 Ymc YnP _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(Yw0 Ye0 Ymc _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yay _ _ _ _ Ras)as Ta;pose proof(Yay _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie&Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yejz start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeYH start mid lower M B U P Mid ltac:(pose proof(Yay _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm e a mv ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit Order)as((k&Nk&Bound) &Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(Yejc mid a h mv(n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Ybxe start e Yen M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n mv)by(intros x W;pose proof(WordRange e eh ToE ltac:(lia)Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(YbV site mv 152/\YbV site mv 160) /\Ya site(strlit "m")mv/\YN6 site mv mv first/\ (forall valid,(forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab ->YejS s1 mv valid) ->YejT site mv valid) /\YejU a site mv/\YejV a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site(watch e)WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists Yc1,Yc0;exact Lay)KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA&TX);split;[|exact(conj KA TX)].
destruct(Yekd start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L&R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia)EtoA ToA Ha Order R Sender Keep)as(key&Name&Pair&Words).
split;[exact(YekH a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name Pair)|].
intros x W;exact(YekI u key(clock site)x(path_mapped _ _ _ _ Ma R)Name(Words x W)).
- exact After. }
destruct Fr as((first&Links&Named&Tables&Target&Header&Older) &Fr&Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(Yejs start e a eh bo arr pl rows n bs cells Yc1 Yc0 M AtE EtoA He Le Cells Ie);[|exact(Yejy start e M B AtE)].
intros d x D Read;exact(Yejv e eh bs pl rows n bo arr d _ He(proj2 Ie d D)Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold Ya in Named,Hm0;rewrite Named in Hm0;injection Hm0 as<-;exact Links|].
split;[exact(Yedw bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras)Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(YEX bo arr pl rows n bs cells e eh a Ma(reached_byte_order _ _ _ _ Rea)Fa)as(_&_&_&_&K1).
destruct(YEX bo arr pl rows n bs cells a mv site Ms(reached_byte_order _ _ _ _ Ras)Fr)as(_&_& (top&Ht&Low&High) &_&K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key[->|In].
+exact(proj2(Yai _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me) (proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top&warm&Ptr&Al&Lim&Room&Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older(YemA start a site mv(proj1 M)Ma Ha Limit AtA Header)))))))))].
apply(Target(YemI e));intros sn s1 tab Q Edge Tab.
exact(proj2(YemJ start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia)Ie He x W)as(Floor&BoundX);exact(Yekj e a eh _ _ x Me He Le(Yejy start e M B AtE)EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c&C).
apply(Yeke a site mv bs pl rows n bo arr c cells Ma(path_mapped _ _ _ _ Ma Ras) (reached_byte_order _ _ _ _ Ras)Ha C(proj2 Ia c C));[|exact Fr].
apply(Yeke e a eh bs pl rows n bo arr c cells Me Ma(reached_byte_order _ _ _ _ Rea)He C(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End QcFY.
Module QcFZ.
Import Qww.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QSa QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qas Qaa QZ Qab QU Qad Qac QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QXx Qag Qez Qa7 Qb2j QcF5 Qxa QHm QAF QAo Qb8 Qlu QR4 QlD Qb2U Qb2V Qb34 Qb2t QcF6 Qb3I QHz QeD QcF7 QpL QcF8 QcF9 Qnh QcFB QOF QaQ QdB Qan QaT Qau Qaa QcX QaP.
Import QqP QU6 QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import Qb2t QcFD QR4 Qas Qcc Qan Qae QG QJ Qa5 QY QaJ Qai QU QN QT QQ Qah Qaf Qac QeD QSa QIm QlD Qb3I Qad Qww Qnh QZ QOF QHz QcFV QcFW QcFX QcFY Qhv.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) ->forall pre m site,reached QG.entry_call start Yaf pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\YpK pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path YnP YcQ site(Ydn false)m ->lower<=clock site ->inv m ->YeYP bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbV site msg 152/\YbV site msg 160) /\ inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\exists e,caller_path Ye0 Yen e(Ydn false)m/\ lower<=clock e/\YemM e site/\Yl site bo 24=Yl e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YuN e bs prop ->YuN site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (YhkN e bs pl rows n bo arr protected/\YVo e/\Yg3d e bs) ->YhkP e lower ->forall c,cells c ->YPd start site bo arr pl rows n bs c protected).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yz9 input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yn4 input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YeiS start pre m lower bs pl rows n bo arr c M(Yac _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,YekB u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yhky input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yelh start e a u bs pl rows n bo arr tx log buf key mv _ M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YelS u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbV site msg 152/\YbV site msg 160) /\inv site/\((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)m/\lower<=clock e/\ inv e/\YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(YhkJ e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yaf pre YcQ site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YJ _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)LocalSite));exact J.
+split.
*rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ PreCode(eq_refl:keeps_key Ybv YhP Yaf=true)LocalSite));exact B.
*split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg&Yhl0&Named&WarmTables&Value&Origin).
pose proof(Yhkz e site bo arr pl rows n bs d tx log buf dir floor fence msg Yhl0(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor WarmTables)as(SiteGroup&Bounded).
pose proof(Yfnc e site bs pl rows n bo arr tx log buf d dir floor fence(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor)as Registration.
assert(SenderRegion:YNM site bs tx msg fence Yhl0).
{ pose proof Data as(_&_&Dom&Byte&Globals).
destruct(YhkT e site bs pl rows n bo arr tx log buf msg fence Yhl0 _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yhh];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
exists key;eexists;exact(conj SenderCell(conj Query(YAr site bs tx msg fence Yhl0 _ Owned))). }
pose proof Origin as(a0&_&_&_&_&_&_&_&_&gas&bank&available&RegWord&BankWord&Free&Sum&Cap).
pose proof(Yg3e e site msg bs Value InBlock)as Range.
assert(EmptyEnv:Yl site msg 24=Word(n2w 0) ->Yhv site msg fence).
{ intro Zero;apply(YhkQ e site msg Yhl0 fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(YekI u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ Yhl0(conj Named(conj WarmTables(conj(ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0&os&fs&Hp0&_&_&BT&TxEnd&_).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as<-.
pose proof Data as(_&_&Dom&Byte&Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(Yeml e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=YhkM e site bs pl rows n bo arr tx log buf h0 protected Group(GapE tx log buf Group)Hp0 LoProtected HiProtected ltac:(lia)Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In Yhh];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(Yhkx input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbV site msg 152/\YbV site msg 160) /\inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)m/\ lower<=clock e/\ YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yac _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(YhkI e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YemK start e a sn s1 mv tab M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcFZ.
