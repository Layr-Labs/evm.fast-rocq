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
Import alignment.
Import Qau Qar Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT Qiq Qab Qar QkZ QBq.
Import QGV SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QaT.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qha Qau Qar Qa7.
Import finite_map alist.
Import lemmas.
Import Qlf Qa7 Qar QcDN Qb0q QGV Qau.
Open Scope N_scope.
  Lemma Yhhi {F}(s:state 64 F)hp(X:word 64->N->Prop)key written second a b tab:Yd1 s hp(fun b0 n=>X b0 n \/(b0=key/\n=24))[auth_row written a;auth_row second b] ->(tab=written \/tab=second) ->forall row,YaC s hp row ->Yq row=tab ->forall p k,YV row p k ->YU key 24 p k.
Proof.
intros(Rows&_)Which row R Addr p k Seg.
destruct Which as[->| ->].
- destruct(Rows(auth_row written a)(or_introl eq_refl))as(Rm&Ap).
assert(Id:row=auth_row written a)by(rewrite<-(YebW s hp row R),<-(YebW s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
- destruct(Rows(auth_row second b)(or_intror(or_introl eq_refl)))as(Rm&Ap).
assert(Id:row=auth_row second b)by(rewrite<-(YebW s hp row R),<-(YebW s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcDb.
Module QcDc.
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
Import Qau Qbh Qa0 Qar Qfq Qae QaL QaC QaT Qa7 QU QQ QN QT QJ QaP Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qiq QQ Qac Qab QaL QN Qar Qae Qad Qbh Qbk Qa0 QkZ QBq Qfi Qey QMw Qk3 QRE QgI.
Import QbJK Q7a QbJL QGV QOa Qaq SiteTracker QUs Qyi QaU Qa2 Qfy Qbz Qb8p QG ProtectedGlobal Qjs Qlf QJ Qa7 Qau QbKv.
Import panLang.
Import QSM QcDb QcDN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertReadX.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=YlI written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  Theorem Yhhj(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgN head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->alayout entry(fun b len=>b=key0/\len=24) ->scan entry ->alayout t(fun b len=>b=key0/\len=24) /\ scan t/\YiQ t written second/\ (forall c,(w2n c+8<=w2n written \/w2n Yy<=w2n c) ->memory t c=memory entry c) /\ (forall h old fresh warm,Yn entry h ->List.Forall2(YaU entry bs)(block_rows++[YaJ])old ->List.Forall2(YaU entry tx)tx_rows fresh ->List.Forall2(YaU entry msg)message_access_rows warm ->Ydc entry h owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory entry a).
Proof.
intros M0 Base Global W S Dist Lex Here En E Flow Init InitCap Key0 Layout(Scan&Sep).
unfold alayout in Layout.
pose proof(path_mapped _ _ _ _ M0 Global)as M.
destruct(Yfj3 head u q args body ls rt written second M W S Lex Here En)as(-> &tab&key&Which&K&T&Arg&V).
assert(Ek:key=key0)by(unfold Ya in K,Key0;rewrite Key0 in K;injection K as E0;exact(eq_sym E0));subst key0.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mu.
destruct(YcNl entry t o(proj1 Mu)E Flow)as[ret ->].
destruct Layout as(hp&a&b&X&H&Al&Cap&Pair&Bounds&Prefix&Cover&Directory&Index).
destruct(YfkR start head u q args key M0 Base Global Lex Here K)as(pre&locals0&z&Visit&_&_&_&KeyHeap&Low&_&_&_&Query&ceiling&Ceil&High&Lim).
pose proof(YfkS head pre initial key M Init InitCap Visit KeyHeap)as InitialFloor.
change(sourceBase<=w2n key)in Low;change(2701131776<=w2n key)in Low.
unfold Yn in H;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ceil;injection Ceil as<-.
pose proof(Yhhi entry hp X key written second a b tab Pair Which)as Away.
destruct(Yfj1 entry t hp X(fun b len=>b=key/\len=24)written second a b tab key ret Pair ltac:(intros p0 k0[O|(-> & ->)];[exact(Bounds p0 k0 O)|split;[lia|split;[lia|exact High]]])Dist Which ltac:(lia)High Away Query H Al Cap Mu T Arg V E)as(top&a0&b0&Top&AlTop&Span&Next&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(NextScan:Yxn t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ YbG t msg/\ YjX t bs tx msg owns X/\ Y72 t top X).
{ refine(YfoF entry t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top owns X Mu Directory Sep H Top AlTop Span Cover Index _ Dom Byte _).
+intros name I;exact(YbP name _(YbL name 8)_(proj1(forallb_forall _ _)setter_scan_names_checked name I)entry t _(proj1 Mu)E).
+intros base len c O C;exact(Kept base len c O C). }
split.
- exists top,a0,b0,X.
split;[exact Top|split;[exact AlTop|split;[exact(proj2 Span)|split;[exact Next|]]]].
split;[intros base len O;destruct(Bounds base len O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj(proj1(proj2(proj2 NextScan)))(conj(proj1 NextScan)(proj2(proj2(proj2 NextScan)))))).
- split.
+split;[eapply Yd6;exact(proj1 NextScan)|exact(proj1(proj2 NextScan))].
+split;[|split].
*exists top,a0,b0;split;[exact Top|split;[exact AlTop|split;[lia|]]];split;[|exact(proj2 Next)].
intros row I;destruct(proj1 Next row I)as(Ready&Apart);split;[exact Ready|].
intros base len c k(-> & ->)Seg;exact(Apart _ _ _ _(or_introl Prefix)Seg).
*intros c[Before|Up].
-- destruct(N.le_gt_cases 88(w2n c))as[L|L].
++apply(Kept _ _ c Prefix);unfold YA;change(w2n Ym7)with 88;lia.
++assert(Bad:~memaddrs entry c)by(change(~memaddrs u c);rewrite(proj2 Mu);intros Inside;pose proof(proj1(YCt c Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf0k entry t _ _ c(proj1 Mu)Bad(Yawr _ _ _ _ setter_decl)E).
-- destruct Which as[->| ->];[apply(YfoL entry t hp written a key ret(proj1(proj1 Pair _(or_introl eq_refl))))|apply(YfoL entry t hp second b key ret(proj1(proj1 Pair _(or_intror(or_introl eq_refl)))))];assumption.
*intros h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0.
destruct(Cover h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0)as(b1&len1&Xb&Cb).
exact(Kept b1 len1 a0' Xb Cb).
Qed.
End InsertReadX.
End QcDc.
Module Q7z.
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
Import Qau QbM Qa0 Qar Qfq Qae QaT Qa7 QU QY QQ QT QJ QZ QaP Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qaa Qiq QQ Qac Qab Qar Qae Qad QbA Qa0 QkZ QBq Qfi QgI.
Import Qaq SiteTracker QUs Qyi QaU QG ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import Qa0 QbA Qau QbM Qbs QcDc QT QJ QG QQ QaT Qae Qad Qab QU Qar Qaa QZ Qh8 Qhl.
Import lemmas.
Import Qyi.
Import Parameters.
Import QcQ Qa0 Qar Qa7 Qau QaT QbA QZ Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac QG Qha Qau Qar Qa7 QcF Qad QER QZG Qaa QaT.
Import extra.
Import ffi.
Import QY Qom Qlf QaU Q6q QT Qad QQ QJ QiQ QZ QU Qac QgU QbX Qab Qau Qfq QbM Qa0 Qa7 QbA Qae Qaa Qar Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qa0 QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import SiteTracker.
Import QEc.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb17 Qb16 Q7X Qc4 QiG Qawf.
Import Qb4A Q7V Qb4j Qb4k.
Import Qb4l QkZ.
Import Qfi Qdr Qa0.
Import QZA.
Import QjA QfD QgI Qbb Qgv.
Import QXi.
Import QTP QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaP QbA QcQ QjH.
Import QjQ.
Import QT QU QQ QZ Qao Qa3 QnV Qa6 QaZ Qac Qaa QG.
Import ProtectedGlobal.
Import Qab QK1 QaN QIs Qaq Qad Qha QaT Qau Qar Qhl Qae Q6q QJ QaU QY QcDN QqV Qyi QWu Qch QcDc Qa7 QbM Qb0q.
Open Scope N_scope.
  Lemma ready_frame {F}(s t:state 64 F)hp stop r:YaC s hp r ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YV r b n ->YA b n cell ->memory t cell=memory s cell) ->YaC t stop r.
Proof.
intros(Base&Width&Wide&C)Le Dm Bm Keep.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yf3 s t hp stop _ _ _(table_lanes r)_ C Le Width eq_refl Dm Bm Keep).
Qed.
  Definition Yc6 {F}(u:state 64 F)(tx:word 64):=exists hp,Yn u hp/\ forall off,(off=16 \/off=48) ->exists row,Yj u tx off=Word(Yq row) /\YaC u hp row.
Lemma Yhhk off:(off=16 \/off=48) ->exists spec,List.In spec tx_rows/\record_offset spec=off.
Proof.
intros[->| ->].
- exists Ywo;split;[unfold Ywo,tx_rows;cbn[List.In];tauto|reflexivity].
- exists(Build_record_table 48 32 32 8);split;[unfold tx_rows;cbn[List.In];tauto|reflexivity].
Qed.
  Theorem Yhhl {F}(head u t:state 64 F)ls(written second:word 64) (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)(owns:word 64->N->Prop) (start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgN head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->YlI written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns(set_locals ls(dec_clock u))(fun b len=>b=key0/\len=24) -> (registered_scan_tables(set_locals ls(dec_clock u))bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG(set_locals ls(dec_clock u))msg) ->Yc6(set_locals ls(dec_clock u))tx ->Yc6 t tx.
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc(hq&Hq&Rd).
destruct(Yhhj head u t ls written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc)as(_& (Sct&_) &_&Kept&Read).
set(entry:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qch.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcNl _ t o(proj1 Me)E Fin)as[ret ->].
pose proof(proj1(proj1 Sc))as(h1&os&fs&ws&Ptr&Al1&Cap1&BsTx1&TxF1&_&_&_&_&_&Bl&Tl&Wl&G&_&_).
pose proof(YmC _ hq h1 Hq Ptr)as Eq1;subst hq.
destruct(YpM _ t h1 ret Me Ptr Al1 Cap1 E)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Yhhk off Hoff)as(spec&Tin&Eoff).
destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Ybo entry tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
rewrite Eoff in SlotI.
assert(Ai:Yq row=Yq item)by(rewrite Slot in SlotI;injection SlotI as E0;exact E0).
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq;apply in_elt).
pose proof(proj1(proj1 G item It))as Ri.
pose proof(YebX entry h1 h1 row item Ready Ri Ai)as Er;subst row.
exists item;split.
- unfold Yj in*;rewrite(Read h1 os fs ws Ptr Bl Tl Wl G);[exact Slot|].
right;left;unfold YA;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(YclD t h1 top item);[|lia].
apply(ready_frame entry t h1 h1 item Ready(N.le_refl _)Dm Bm).
intros b0 n0 cR Seg C;apply(Read h1 os fs ws Ptr Bl Tl Wl G).
right;right;right;exists item,b0,n0;exact(conj It(conj Seg C)).
Qed.
End Q7z.
Module QcDd.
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
Import Qau QbM Qar Qfq Qae QaT Qa7 QT QJ QZ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QZ QT Qaa Qiq Qab Qar Qae QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import Qau QbM Qbs QcDc QT QJ QaT Qae Qab Qar Qaa QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qar Qa7 Qau QaT QZ Qaa.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qha Qau Qar Qa7 QcF Qaa QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QJ QiQ QZ QgU QbX Qab Qau Qfq QbM Qa7 Qae Qaa Qar Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaP.
Import QT QZ Qao Qa3 QnV Qa6 QaZ Qaa.
Import ProtectedGlobal.
Import Qab QK1 QaN QIs Qha QaT Qau Qar Qhl Qae Q6q QJ QcDN QcDc Qa7 Q7z QbM.
Open Scope N_scope.
  Lemma YGi {F}(s t:state 64 F)tx hp top:Yc6 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<=w2n hp ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yc6 t tx.
Proof.
intros(hq&Hq&Rd)H Ht Le Dm Bm TxH Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq;injection Eq as<-.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
exists row;split.
- unfold Yj in*;rewrite Keep;[exact Slot|].
destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt hq);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b n cR Seg C;destruct(Ydn s hq row b n Ready Seg)as(_&Hi).
apply Keep;unfold YA in C;lia.
Qed.
End QcDd.
Module QcDe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI QZ QJ QT Qfp QbJ Qae QaX QGU Qlf Qat Qbs QaT.
Import panSem.
Import Qa0 QaT QbA Qau QbM Qbs Qae QZ Qab.
Import finite_map alist.
Import QT QJ QaI.
Import asm.
Import QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QIc QZ Q7z QbM.
Open Scope N_scope.
    Lemma Yhhm {F}(s:state 64 F)bs tx fence hp:YeiA s bs tx fence ->Yn s hp ->w2n fence<=w2n hp ->Yc6 s tx.
Proof.
intros(old&fresh&Bl&Tl&Rd)H Le.
exists hp;split;[exact H|].
intros off Hoff.
destruct(Yhhk off Hoff)as(spec&Tin&Eoff).
destruct(Ybo s tx tx_rows fresh spec Tl Tin)as(pre&item&post&Eq& ((_&Slot) &_)).
rewrite Eoff in Slot.
exists item;split;[change(Yj s tx off=Word(Yq item))in Slot;exact Slot|].
apply(YclD s fence hp item);[|exact Le].
apply Rd;apply in_or_app;right;rewrite Eq;apply in_elt.
Qed.
End QcDe.
Module QcDf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdC Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq QbM Qa0 QdC Qa7 Qbh QaC QaL Qae Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QbM QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs QaC Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf QbKz Qey Qat QbM Qa0 Qbh QaT Qbk QbW.
Import QgI Qdr Qau Qa7 Qar Qae QJ Qad Qab QQ QT QaP.
Import QaL QaC QkZ.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC Qbk Qbh QaL Qey QWu QT QJ QQ Qae Qad Qab Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QbMx QSM QdC QbM.
Open Scope N_scope.
  Theorem Yhhn {F}{extra:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->YbG s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t extra/\ YbG t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YmC s h hp H0 H)as E;subst h.
destruct(Yfu0 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YxZ s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydn s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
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
Import QdC Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qau QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq QdC Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import Qbs Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf QbKz Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq QT Qiq Qab.
Import QkZ QBq.
Import Qdr QaT QaP.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA QdC Qau.
Open Scope N_scope.
  Lemma Yhho {F}{E:word 64->N->Prop}(s t z:state 64 F)(hp stop:word 64)(X:word 64->N->Prop)pair moved(lo written:word 64):Yd1 s hp(fun b len=>X b len \/E b len)pair ->Yd1 t stop(YtC lo written)pair -> (forall row,List.In row pair ->Yau(YV row)moved) ->memory z=memory t ->memaddrs z=memaddrs t ->be z=be t ->Yd1 z stop(fun b len=>(X b len \/YV moved b len) \/E b len)pair.
Proof.
intros Pre Post PA Mz Dz Bz.
pose proof(YxZ t z stop stop _ pair Post(N.le_refl _)Dz Bz(fun r b n a _ _ _=>f_equal(fun m=>m a)Mz))as G.
split;[|exact(proj2 G)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b n c k[[Xb|Mb]|Eb]Sg.
- exact(proj2(proj1 Pre r I)b n c k(or_introl Xb)Sg).
- exact(YCG r moved(PA r I)b n c k Mb Sg).
- exact(proj2(proj1 Pre r I)b n c k(or_intror Eb)Sg).
Qed.
End QcDg.
Module QcDh.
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
Import Qcy Qcv Qau QbM Qar Qfq Qae QaT Qa7 QT QJ QZ QaP QaQ Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import QZ QT Qaa Qiq Qab Qar Qae QbA QaQ QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import QbA Qau QbM Qbs QcDc QT QJ QaT Qae Qab Qar Qaa QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qar Qa7 Qau QaT QbA QZ Qaa.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qha Qau Qar Qa7 QcF Qaa Qcv QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QJ QiQ QZ QgU QbX Qab Qau Qfq QbM Qa7 QbA Qae Qaa Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf.
Import QhS Qms Qhi Qgq Qj0 Qh8.
Import Qao Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QcDc QaQ Qab QT QJ Qp8 Qeg Qat Qhl Qar Qau Qcv Qae QZ Qa7 Qaa QaT QbA QaP Qcy Q7z QbM.
Open Scope N_scope.
  Theorem Yhhp {F}(s t:state 64 F)bs tx msg fence first owns hp top:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yc6 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yc6 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own(hq&Hq&Rd)H Ht Le TxEnd Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhhk off Hoff)as(spec&Member&Eoff).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya8 s h hq q row Rq(YaQ s hq row Ready)).
change(Yj s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yj in*;rewrite Keep;[exact Slot| |];destruct Hoff as[-> | ->];rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydn s hq row b len Ready Seg)as(L&Hi).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
unfold YA in C.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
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
Import Qau Qa7 Qlf Qae QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qae Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 Qae QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq QT Qiq Qab.
Import QkZ QBq.
Import Qdr QaT Qae QaP.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA.
Import Qau QSM.
Open Scope N_scope.
  Lemma Yhhq {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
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
Import Qau Qa7 Qlf Qae QZ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau QiQ QZ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QZ QgU QbX Qab Qau Qfq Qa7 Qbh QaC Qae Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qbh.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QaC QZ Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat Qbh QaT.
Import Qdr Qau Qa7 Qae QJ QZ Qab QT QaP.
Import QaC QkZ.
Import pan_commonProps.
Import Qat Qfq QT Qiq Qab.
Import QkZ QBq.
Import Qdr QaT Qbh Qae QaP QZ.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA.
Import Qau QaC QSM.
Open Scope N_scope.
  Lemma Yhhr {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma Yhhs {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma Yhht {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->exists w1,List.In w1 wl/\Yj s msg 152=Word(Yq w1).
Proof.
intros W;unfold QaC.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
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
Import QGV Qau Qa7 Qar Qlf QU Qae QOa QZ QQ QJ QcI Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 Qa7 QbA QcI Qae Qaa Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar Qa0 QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qdg Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae QvH.
Import Qar Qbs QbA QZ Qaa QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qdg QbKy Qat Qaa Qa0 QbA QaT.
Import QgI Qdr Qau Qa7 Qar Qae QJ QZ Qab QQ QT QU QaP.
Import QcI QkZ QbL7 Qcv.
Import pan_commonProps.
Import Qat Qfq QT Qiq QQ Qab.
Import QkZ QBq.
Import Qdr QaT Qa0 QbA Qae QaP Qar QZ QU Qaa QgI.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA Qcv.
Import Qau QbLI QbKy QbL7 QSM QcI QbLN QbMv QcDj Qv4 Qaz5 Qdg.
Open Scope N_scope.
  Theorem Yhhu {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yav r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->storage_before s tx fence ->storage_before t tx fence.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(Yhhr s h1 hp Ptr H)as E1;subst h1.
pose proof(Yhhr s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yftu s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(Yhhr s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfot s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfoR s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfog s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhhs t z stop Gzt Hs)as Hz.
pose proof(Yid t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhht s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(tab&TsN& (DomS&Field) &Root&Below&End).
assert(InPeer:List.In(Build_record_table 32 20 24 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tl InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
change(Yj s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
pose proof(Qaz5.YeWN(os++fs)wl q r ND IqCold Iw)as Ne.
pose proof(proj2 G r q Iw' IqFull(not_eq_sym Ne))as Apq.
exists(Yq q);split;[rewrite(Gk _(or_intror(or_introl eq_refl)));exact TsN|].
split;[split;[rewrite Dts;exact DomS|]|split;[|exact(conj Below End)]].
- unfold Yj in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Field|].
unfold YA;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- unfold Yej,Yj in*.
rewrite(Keep(Yq q)88(Yq q+n2w 56)%w);[exact Root|lia|lia|lia| |].
+intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
+unfold YA;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End QcDk.
Module QcDl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU Qae QOa QZ QQ QJ QcI Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa7 QbA QcI Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qar Qbs Qbi QbA QZ Qaa QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf QbKy Qat Qaa QbA QaT.
Import QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qab QQ QT QU QaP.
Import Qcy QcI QkZ QbL7 Qcv.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import Qdr.
Import QOa SiteTracker.
Import QZA.
Import QbLI QbKy QbL7 QbMv QcDj Qaz5.
Import Qbs.
Import QaX.
Import QcF.
Import Qom.
Import QjA QgI Qbb Qgv.
Import QXi.
Import QbLN Qcy Qcv QGV QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaP QbA.
Import QT QU QQ QZ Qao Qa3 QnV Qa6 QaZ Qaa.
Import Qbi ProtectedGlobal QcI.
Import Qab QK1 QaN QIs Qha QaT Qau Qar Qhl Qae Q6q QJ QcDN QcDc Qa7 Q7z.
Open Scope N_scope.
  Theorem Yhhv {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yav r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yc6 s tx ->Yc6 t tx.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(Yhhr s h1 hp Ptr H)as E1;subst h1.
pose proof(Yhhr s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yftu s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(Yhhr s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfot s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfoR s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfog s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhhs t z stop Gzt Hs)as Hz.
pose proof(Yid t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhht s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(hq&Hq&Rd).
pose proof(Yhhr s hq hp Hq H)as Eq0;subst hq.
exists stop;split;[exact Hs|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot0&RdyR).
destruct(Yhhk off Hoff)as(spec&Member&Eoff).
destruct(Ybo s tx _ fs _ Tl Member)as(xs&q&ys&EqF& (_&Sl) &_).
rewrite Eoff in Sl.
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite EqF;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
assert(Same:q=row).
{ apply(Ya8 s hp hp q row(proj1(proj1 G q IqFull))(YaQ s hp row RdyR)).
change(Yj s tx off=Word(Yq q))in Sl;congruence. }
subst q.
pose proof(Qaz5.YeWN(os++fs)wl row r ND IqCold Iw)as Ne.
pose proof(proj2 G r row Iw' IqFull(not_eq_sym Ne))as Apq.
destruct(proj1(proj1 G row IqFull))as(Bq&Wq&Wide&Rep).
exists row;split.
- unfold Yj in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Slot0|].
unfold YA;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hp stop row RdyR Bl1 Dts Bts).
intros b len cR Seg C.
destruct(YcF s hp _ _ _ _ Rep Bq Wide b len Seg)as(L88&L24&Lhp).
apply(Keep b len cR L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k Seg Sg).
Qed.
End QcDl.
Module QcDm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU Qae QOa QZ QQ QJ QcI Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau Qar QiQ QZ QU.
Import alignment.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa7 QcI Qbh QaC Qae Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ Qbh.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qar Qbs Qbi QaC QZ QcI Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf QbKy Qat Qbh QaT QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qab QQ QT QU QaP.
Import QaC Qcy QcI Qk3 QkZ QbL7 Qcv Qq9.
Import pan_commonProps.
Import Qat Qfq QbW QT Qiq QQ Qab.
Import QkZ QBq.
Import Qfi Qdr QaT Qbh Qae QaP Qar QZ QU QgI.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA Qcv Qbi QTP.
Import Qau QbLI QbKy QbL7 QaC QSM QcI Qk3 Qq9 Qcy QbLN QbMv QbLJ QcDg.
Open Scope N_scope.
  Lemma YvO {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma Yhhw {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma Yhhx {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->exists w1,List.In w1 wl/\Yj s msg 152=Word(Yq w1).
Proof.
intros W;unfold QaC.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
Qed.
Theorem Yhhy {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yav r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YiQ t written second/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ w2n fence<=w2n msg/\w2n msg+176<=w2n first.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&_&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(YvO s h1 hp Ptr H)as E1;subst h1.
pose proof(YvO s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yftu s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YvO s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfot s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfoR s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfog s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhhw t z stop Gzt Hs)as Hz.
pose proof(Yid t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhhx s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yq w1=Yq r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
assert(Lz:YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z Ex).
{ exists stop,a0,b0,(fun b len=>X b len \/YV moved b len).
split;[exact Hz|split;[exact Als|split;[exact Bl2|split]]].
{ exact(Yhho s t z hp stop X[auth_row written a0;auth_row second b0]moved Ym7 written Group Gt PAm Mzt(eq_sym Dtz)(eq_sym Btz)). }
split;[|split;[left;exact Pre|split;[|split]]].
- intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct(proj1 Trz)as(Bm&Wm&Sm&Rpm);exact(YcF z stop _ _ _ _ Rpm Bm Sm base len Mb).
- exact(Yfov s z bs tx msg fence first owns X hp os fs wl r moved stop H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fz Iw' Hz(proj1 Trz)Am(fun base bytes cell P1 P2 P3 P4 P5=>eq_trans(f_equal(fun m=>m cell)Mzt)(Keep base bytes cell P1 P2 P3 P4 P5))).
- exact(Yfou z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCz(fun b len P=>or_introl P)).
- assert(Gz:FLOOKUP(globals z)(Yaf false)=FLOOKUP(globals s)(Yaf false)).
{ rewrite Gzt;exact(Gk _(or_intror(or_intror(or_introl eq_refl)))). }
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)r).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yq index)88(or_introl(conj eq_refl eq_refl)))wl r c k Wl Iw(proj1 Tr)Sg). }
assert(Hd:YQZ s z(Yq index)).
{ intros c C;rewrite Mzt;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx C). }
exact(Yfow s z hp stop index moved X H Name Ready IxCov Gz Hd Hz). }
split.
- refine(YQ5 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z t stop stop _ Lz Ixz Mz Hz Hs Als(conj(N.le_refl _)Bl2)_ Dtz Btz _).
+intros k _;rewrite<-Gzt;reflexivity.
+intros c _;exact(f_equal(fun m=>m c)(eq_sym Mzt)).
- split;[exact(Yy2 z t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Mz(eq_sym Mzt)(eq_sym Gzt)Dtz Btz Fo(conj(Yd6 z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCz)Ixz))|].
split;[exists stop,a0,b0;exact(conj Hs(conj Als(conj Bl2 Gt)))|].
split;[intros b1 len c O C;rewrite<-Mzt;exact(Fz b1 len c O C)|exact(conj L3 L4)].
Qed.
End QcDm.
Module QcDn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qae Qaa Qad QaN Qab Qaj QJ QQ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QPk QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import Qaj QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qb1 Qa7 Qao Qbv.
Import panSem.
Import QGV Qau Qa7 Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ Qbv Qae Qaa Qao Qb1.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA QDr Qb1 Qbv Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qau Qa7 Qae QJ Qad Qab QQ QT QaP.
Import QaQ Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import QPk Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a QVq Qh8 Qhl.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X QGV Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Qdu QpX Qaj QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA Qau QaT Qa7 QbMy Qb1 Qbv Qk3 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp QPk QQ Qdu QaQ QjA Qfi QgI Qad Qae Qaa QWs QcK Qb0l Qhl QJ QaP Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QbN4 QcDf Qv4 Q7z QcDd QcDm.
Open Scope N_scope.
  Theorem Yhhz {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n a<w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAc _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYr _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh s t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YGi s t tx hp top RdS H Ht Sp1 Dm Bm);[lia|intros a Ha;apply Keep;lia]]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvO _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
Theorem Yhi0 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Eq Dm Bm watch J(Js&KRw).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
apply(Yhhz head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Me Pre Ord);[|intros key _;now rewrite Gl|exact Dm|exact Bm|intros j _;now rewrite Mem|exact KRw|exact Js].
intros hp H;pose proof Js as((_&_&Tb&_) &_);pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YvO _ hq hp Hq H)as E;subst hq.
exists hp;split;[unfold Yn;now rewrite Gl|split;[exact Al|split;[lia|split;[exact Cap|intros a _;now rewrite Mem]]]].
Qed.
End QcDn.
Module QcDo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA Qat Qar Qfx Qbs Qae Qaa Qad QaN QY Qab QJ QG QQ QN QT Qac QaI Qfp Qah ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf Qbm QGV QFK Qbz QSM.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Import Parameters.
Import Qa8 QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QgU Qan Qel QbX Qab Qau Qfq QbM.
Import Qbs Qaa Qb1 Qa7 Qct Qaq Qar Qao Qbv.
Import panSem.
Import QGV Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qau QiQ Qbv Qae Qaa Qar Qao Qb1.
Import asm.
Import Qj6 Qke QaS.
Import list.
Import alist.
Import Base.
Import QT QN Qbz QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qbm Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qan Qah Qa8 Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU Qel QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg Qbz.
Import Classical.
Import QJ Qaq Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qb1 Qbv Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ Qa8 QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qar Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QbM Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar Qae QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ Qct Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QbJJ QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK Qb0l Qb3g QaN QbEy.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X Qaw QGV Qlf QbM Qau Qar Qa7 QbJB Qab QFK QbJI QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae Qaa Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QaS Q7q QG Qan Qah Qdu QpX QaU Qbm QbK8 QbJp QDB Qbz.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q QaS Qa8 QSM QGV Qxe Qaw Qc4 Qat Qkj QdP Qp5 Qa6 QlW.
Import QjF Q5a Qao.
Import QqW QeN SiteTracker.
Import QpX QcK QZA QaQ QaT Qel QbN4 QbN2 QbK8 QbJI QU5 Qch Qb1 Qbv Qk3 Qau QbM Qa7 QbMy QN QT QJ QQ Qac QY Qab Qbm QaU Qb0l QaP Qaq Qad Qae Qlf Q7X Qaa QaN Qah QfC QG Qke Qct Qar Qbj8 QbEy Q7q QbJJ QcDf Qv4 Q7z QcDh QcDm.
Open Scope N_scope.
  Theorem Yhi1 {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64)(rv:panSem.v 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yk6(set_locals ls(dec_clock x)) ->reached YeB st Yk6(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->o=Some(panSem.Return rv) ->rv<>ValWord(n2w 0) ->YZ(set_locals ls(dec_clock x))bs tx msg fence first owns ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->exists key,Yn(set_locals ls(dec_clock x))key/\rv=ValWord key/\ J t/\YZ t bs tx msg fence first(YkI owns key) /\(forall a,YcJ key 20 a ->YA key 24 a).
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Ret Nz RTo Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk6)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQC _ _ _ _ Re)(Yab _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydn _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfiv _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1d o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfuA _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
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
exact(Yfu7 start _ a wsF M(Yab _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhB Yk6 _ _(proj1 Me)(Yflt input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
subst o.
destruct(YfVn _ t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YvO _ top(Yac hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfVi start _ t rv M(Yab _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
exists hp;split;[exact H|split;[exact Erv|]].
assert(KR:YZ t bs tx msg fence first(YkI owns hp))by exact(YgpG _ t bs tx msg fence first hp _ owns RTo Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
refine(conj _(conj KR Words)).
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhhp _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvO _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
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
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ QcI QaU Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QcI Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa7 QcI QaL Qae Qaa Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qar QaL Qbs QZ Qaa QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaL QcI QkZ QbL7 Qcv.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qfi Qdr QaT Qae QaP Qar Qad QgI.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA Qcv.
Import Qau QaL QSM QcI.
Import QT QU QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC QbMz QbL7 Q5a Qao Qaa QbLN QbMv QaU.
Import Parameters.
Import Qv4 QcDk Q7z QcDl QcDm.
Open Scope N_scope.
  Theorem Yhi2 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)r(key:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaR s hp r/\w2n key+24<=w2n hp) ->Yav r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yj s msg 152=Word(Yq r) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t.
Proof.
intros M Fr Ev Slot Ha TrK Bytes Aa Ap Run Fin S152 Bo To Fo watch J((Lay& (_&Ix) &_&Wt) &PL&StS&RdS).
destruct(Yfu2 s t o(proj1 M)Run Fin)as(ret& ->).
pose proof Lay as Lay0;pose proof Lay as Lay1.
destruct(Yhhy s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo)as(Lt&Sct&Tbt&OwnF&Lm1&Lm2).
destruct Lay0 as(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
destruct(TrK hp H)as(Tr&Ka).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay1 hp a0 b0 H GroupB)as RTo.
destruct(Yftu s bs tx msg fence first _ child RTo(ex_intro _(Yq r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YvO s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yq row=Yq r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
assert(KF:forall hp' r',Yn s hp' ->Yj s msg 152=Word(Yq r') ->Ybj s hp' r' ->w2n key+24<=w2n hp' /\Yau(fun c k=>c=key/\k=24)r' /\Yd1 s hp'(YtC Ym7 written)[auth_row written a0;auth_row second b0] /\ (forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r')).
{ intros hp' r' H' S' R'.
pose proof(YvO s hp' hp H' H)as E3;subst hp'.
assert(Ar:Yq r'=Yq r)by(rewrite S152 in S';injection S' as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s hp hp r' r R'(proj1 Tr)Ar)as Er;subst r'.
exact(conj Ka(conj Ap(conj GroupB PA0))). }
destruct(Yfoh s t bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child key written second a0 b0 ret M Fr Ev PL(ex_intro _ _ Slot)Ha Aa KF Run)as(_&_&_&_&_&_&_&_&_&_&_&PLt).
destruct(Yfog s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(Hi&_).
split;[|exact(conj PLt(conj(Yhhu s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo StS)(Yhhv s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo RdS)))].
split;[exact Lt|split;[exact Sct|split;[exact Tbt|]]].
intros a W;rewrite<-(Wt a W).
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(HL:w2n Yy=2952790016)by(vm_compute;reflexivity).
pose proof(w2n_lt first)as FL.
unfold YH,scratchStart,scratchEnd in Fr;destruct Fr as(F1&F2&_).
destruct W as[->|[->|[->|[->| ->]]]].
1-3:apply Hi;rewrite HL,Yo by lia;lia.
1-2:apply(OwnF fence(w2n first-w2n fence)_ Fo);unfold YA;rewrite Yo by lia;lia.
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
Import QGV QPD Qau Qa7 Qlf QU QaD Qae QZ QQ QJ QcI QaU Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau Qp6 QaD QiQ QZ QU.
Import alignment.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QgU QaD QbX Qab Qau Qfq Qa7 QcI Qae Qao QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ QaD.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QZ QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a QPD Qat QaT.
Import Qfi QgI Qdr Qau Qa7 Qae QJ QZ Qab QQ QT QU QaP.
Import QcI QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qfi Qdr QaT Qae QaP QgI.
Import QGV SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import Qau QSM QcI.
Import QT QU QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a QaU Qa7 Qao QbN0 QbMz Qv4 Q7z QcDp.
Open Scope N_scope.
  Lemma Yhi3 {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
Theorem Yhi4 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yj s msg 152=Word(Yq r) ->(forall hp,Yn s hp ->YaR s hp r) ->aligned 3 key/\Yau(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t.
Proof.
intros M Fr Ev KeyP Run0 Fin Bo To Fo watch J J0.
destruct(Yfu2 s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(Yfu5 s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run(proj1(proj2 J0)))as(r&S152&Slot&Bytes&TrR).
destruct(Yhi3 s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
exact(Yhi2 head s t child r key o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Fr Ev Slot Ha(fun hp H=>conj(TrR hp H)(Ka hp H))Bytes Aa Ap Run0 Fin S152 Bo To Fo J0).
Qed.
End QcDq.
Module QcDr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QGV QPD Qau Qa7 Qlf QU Qad Qae QZ QQ QJ QcI QaU Q6q QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcI Qau Qp6 QiQ QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU QgU QbX Qab Qau Qfq Qa7 QcI Qae Qao Qcv QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QZ QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a QPD Qat QaT.
Import Qfi QgI Qdr Qau Qa7 Qae QJ QZ Qad Qab QQ QG QN QT QU QaP.
Import QcI QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qfi Qdr QaT Qae QaP Qad QgI.
Import Q7a QGV SiteTracker QG ProtectedGlobal Qlf QJ.
Import QZA Qcv QTP.
Import Qau QSM QcI.
Import QT QN QU QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a QaU Qa7 Qao QbN0.
Import QqW QeN SiteTracker.
Import QpX Qlf QcK Qp6 QaN.
Import ProtectedGlobal QG Qad QU Qab QQ.
Import QN QT Qae QJ QbN0 Q7q QPD QZA QTP Qch Q7a Qv4 Q7z QcDq QcDm.
Open Scope N_scope.
  Lemma Yhi5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yu1 s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yj s msg 152=Word(Yq r) /\forall hp,Yn s hp ->YaR s hp r.
Proof.
intros(RM&_&W152&_).
destruct W152 as(h1&r&G152&Tr1).
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(Yfu3 s msg warm Wl)as(w1&Iw&Ew1&_).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yq w1=Yq r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|].
intros hp H;pose proof(YvO s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
Theorem Yhi6 {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Ytm]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaR s hp r0 ->Yj s msg 152=Word(Yq r0) ->YQZ s z(Yq r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->J t'.
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Yk6)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfVn(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(Yds _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhi5 s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yac hp(n2w 24)))by exact Hz.
refine(Yhi4 head _ t' child o' written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Fr Evu _ Run Fin Bo To Fo Jw).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yj(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yj s msg 152).
{ unfold Yj;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yq r=Yq r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YQZ s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yq r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YGU s _ hp(Yac hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(Yebw s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YvO _ hp'(Yac hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcDr.
Module QcDs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QGV QPD Qau Qa7 Qlf QU Qad Qae QZ QQ QJ QcI QaU Q6q QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcI Qau Qp6 QiQ QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU QgU QbX Qab Qau Qfq Qa7 QcI Qae Qao QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QZ QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a QPD Qat QaT.
Import Qfi QgI Qdr Qau Qa7 Qae QJ QZ Qad Qab QQ QG QN QT QU QaP.
Import QaQ QcI QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qfi Qdr QaT Qae QaP Qad QVq QgI.
Import Q7a QGV QbJJ SiteTracker QG ProtectedGlobal Qlf QJ.
Import QZA QTP.
Import Qau QaQ QSM QcI.
Import QT QN QU QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a QaU Qa7 Qao.
Import QqW QeN SiteTracker.
Import QpX QcK Qp6 QaN.
Import ProtectedGlobal Qab.
Import QN QPD QZA QTP Qch Q7a QaT Qlf Qau Qa7 Qae Qad Q7q QT QU QJ QQ QG QcD5 QbJJ QVq Qv4 Q7z QcDr QcDm.
Open Scope N_scope.
  Theorem Yhi7 {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Ytm]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaR s hp r0 ->Yj s msg 152=Word(Yq r0) ->YQZ s z(Yq r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->forall key,rv=ValWord key ->YZ z bs tx msg fence first(YkI owns key) ->YZ t' bs tx msg fence first(YkI owns key).
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw key0 Ek0 RTz.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Yk6)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfVn(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
rewrite Erv in Ek0;injection Ek0 as<-.
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(Yds _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhi5 s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yac hp(n2w 24)))by exact Hz.
assert(RTw:YZ(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))bs tx msg fence first(YkI owns hp)).
{ pose proof RTz as(hz&_&_&_&Hz0&Az&Lz&_).
destruct(YAc z bs tx msg fence first hz _ RTz Hz0)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))hz Hz0 Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
refine(Yhh1 _ t' child o' bs tx msg fence first(YkI owns hp)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Evu _ Run Fin(proj1(proj2 Jw))RTw(or_introl Bo)(or_introl To)(or_introl Fo)).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yj(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yj s msg 152).
{ unfold Yj;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yq r=Yq r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YQZ s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yq r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YGU s _ hp(Yac hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(Yebw s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YvO _ hp'(Yac hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcDs.
Module QcDt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA Qat Qar Qfx Qbs QaN QY Qab QJ QG QQ QT Qac QaI Qfp Qah ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qa8 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac QgU Qan Qel QbX Qab Qau Qfq.
Import Qbs Qa7 Qct Qaq Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QQ QJ QaU Q6q QT.
Import extra.
Import QT QQ Qab QJ Qau QiQ Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qan Qah Qa8 Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU Qel QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ Qa8 QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ QY Qab QQ QG QT QaP.
Import QaQ Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import Q7a QbJJ QZA.
Import QWs Qfi QjA QcK Qb0l Qb3g QjQ QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg.
Import QT QJ Qaq QY Qac SiteTracker Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Q7q QG Qan Qah Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import Qa8 QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF Q5a.
Import QqW QeN SiteTracker.
Import QpX QZA QaT Qel Qch Qau Qa7 Qlf Q7X QaN QfC Qct Q7q QbJJ QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK Qaw QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI Qac Qah QWs Qb0l Qhl QaU QJ Qaq QaP QT Qab.
Import ProtectedGlobal.
Import Qao QG Qke QcK QY QbN6 Q7a Qv4 Q7z QcDn QcDo QcDs QcDr.
Open Scope N_scope.
  Theorem Yhi8 {ExtraR:word 64->N->Prop} input ctxt s0 k(head sc z t:state 64 HostMemory.HostMemory)(child:word 64)(rv:panSem.v 64)b ls rt o body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmD sc ->reached YeB st YmD sc ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF)) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->QJ.entry_call sc(strlit "recover_authority")[Ytm]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals sc)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals sc)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))=(o,t) ->Yah o ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J sc ->exists key,rv=ValWord key/\J t/\YZ t bs tx msg fence first(YkI owns key) /\ (forall a,YcJ key 20 a ->YA key 24 a).
Proof.
intros D start Rs Rst Room Sp Keys Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Er Nz Evu En Run Fin watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
assert(Here:YN YmD(strlit "recover_authority")[Ytm])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
pose proof(YbI _ sc _ sc _ _ body1 ls1 rt1(reached_root _ _)Here Enr)as Inside.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enr)as Id;change(body1=Yk6)in Id;subst body1.
pose proof(@Yhi0 _ ExtraR head sc(set_locals ls1(dec_clock sc))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord eq_refl eq_refl eq_refl)as Tr1.
pose proof Js as Js0;pose proof(proj1(proj1(proj2(proj1 Js0))))as Sc0.
assert(J1:J(set_locals ls1(dec_clock sc))).
{ refine(proj1(Tr1(conj Js _)));refine(YdZ sc bs tx msg fence first owns _ _(proj1 Sc0));intros b0 len[O|[]];exact O. }
pose proof(proj1(proj1(proj2(proj1 J1))))as Sc1.
destruct(Yhi1 input ctxt s0 k head sc z child[Ytm]Yk6 ls1 rt1(Some(panSem.Return rv))written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF rv D(reached_trans _ _ _ _ _ _ Rs Inside)(reached_trans _ _ _ _ _ _ Rst Inside)Room Sp Keys Enr Er I eq_refl Nz(proj1 Sc1)Fr Own Pre BsA ArrF BsW Ord J1)as(key&Hk&Erv&Jz&KRz&Words).
pose proof(YI _ _ _ _ Er Ms)as Mz.
assert(Jw:J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))).
{ refine(proj1(@Yhi0 _ ExtraR head z(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mz Pre Ord eq_refl eq_refl eq_refl(conj Jz _))).
refine(YdZ z bs tx msg fence first owns _ _(proj1(proj1(proj1(proj2(proj1 Jz))))));intros b0 len[O|[]];exact O. }
pose proof(YfuF start st sc z bsF wsF Yk6 ls1 rt1 rv bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child M(Yab _ _ _ D)Room Sp Keys Rst Rs(proj1(proj2 Js))Enr Er)as HdrKeep.
exists key;split;[exact Erv|split;[|split;[|exact Words]]].
- exact(Yhi6 head sc z t child rv b ls rt o Yk6 ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw).
- exact(Yhi7 head sc z t child rv b ls rt o Yk6 ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw key Erv KRz).
Qed.
End QcDt.
Module QcDu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QbKS QjA Qat Qfx Qbs Qaa QaN QY Qab QJ QG QQ QN QT Qac QaI Qfp Qah ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf Qbm QGV QFK Qbz QSM.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Import Parameters.
Import Qa8 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QgU Qan Qel QbX Qab Qau Qfq QbM.
Import Qbs Qaa Qb1 Qa7 Qaq Qao Qbv.
Import panSem.
Import QGV Qau QbM Qa7 Qlf QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau QiQ Qbv Qaa Qao Qb1.
Import asm.
Import Qj6 Qke QaS.
Import list.
Import alist.
Import Base.
Import QT QN Qbz QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Qbm Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qan Qah Qa8 Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU Qel QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qbz.
Import Classical.
Import QJ Qaq QbJ Qkz QeN Qom.
Import Qan QoA QDr Qb1 Qbv Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab Qa8 QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QbM Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 QJ QY Qab QQ QG QN QT QaP.
Import Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb Q5a Qh8 Qhl.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X Qaw QGV Qlf QbM Qau Qa7 QbJB Qab QFK QbJI QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QaS Q7q QG Qan Qah Qdu QpX QaU Qbm QbK8 QbJp QDB Qbz.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QaS Qa8 QSM QGV Qxe Qaw Qah Qc4 Qat Qkj QdP Qp5 Qa6 QlW.
Import QjF QfC Q5a Qao QaU.
Import QqW QeN SiteTracker QJ.
Import QaN QpX Qlf QT QQ Qac QN Qaa Qab QcK QY QG QZA Qau QaT Qa7 Qel QbN4 QbMy QbN2 QbK8 QbJI QU5 Qaq QbM Qch Q7q Qb1 Qbv Qk3 QcDf Qv4 Q7z QcDh QcDm.
Open Scope N_scope.
  Theorem Yhi9 {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yk6(set_locals ls(dec_clock x)) ->reached YeB st Yk6(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->J t.
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk6)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQC _ _ _ _ Re)(Yab _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydn _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfiv _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1d o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfuA _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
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
exact(Yfu7 start _ a wsF M(Yab _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhB Yk6 _ _(proj1 Me)(Yflt input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhhp _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvO _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcDu.
Module QcDv.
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
Import Qcy Qcv Qau Qar Qfq Qae QaT Qa7 QT QJ QZ QaP QaQ Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import QZ QT Qaa Qiq Qab Qar Qae QbA QaQ QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import QbA Qau Qbs QcDc QT QJ QaT Qae Qab Qar Qaa QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qar Qa7 Qau QaT QbA QZ Qaa.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qha Qau Qar Qa7 QcF Qaa Qcv QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QJ QiQ QZ QgU QbX Qab Qau Qfq Qa7 QbA Qae Qaa Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf.
Import QhS Qms Qhi Qgq Qj0 Qh8.
Import Qao Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QcDc QaQ Qab QT QJ Qp8 Qeg Qat Qhl Qar Qau Qcv Qae QZ Qa7 Qaa QaT QbA QaP Qcy Q7z.
Open Scope N_scope.
  Theorem YhiA {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:YZ s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->Yc6 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Yc6 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhhk off Hoff)as(spec&Member&Eoff).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya8 s h hq q row Rq(YaQ s hq row Ready)).
change(Yj s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yj in*;rewrite Keep;[exact Slot|right];destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
unfold YU,YA in*.
apply Keep;lia.
Qed.
End QcDv.
Module QcDw.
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
Import Qcy Qau QbM Qa0 Qfq QaT Qa7 QU QQ QT QJ QZ QaP QaQ Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qiq QQ Qab Qbk Qa0 QaQ QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import Qa0 Qau QbM Qbs QcDc QT QJ QQ QaT Qab QU QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qa0 Qa7 Qau QaT QZ.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import QQ QaX.
Import SourceSemantics.
Import Qbk Qha Qau Qa7 QcF QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QQ QJ QiQ Qbk QZ QU QgU QbX Qab Qau Qfq QbM Qa0 Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qa0 Qbk QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf.
Import QhS Qms Qhi Qgq Qj0 Qh8.
Import Qao Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QqV QWu QcDc QaQ QQ Qab QT QJ Qp8 Qeg Qat Qhl Qau Qa0 QZ Qa7 QaT QU QaP Qbk Qcy Q7z Qb3V QbM.
Open Scope N_scope.
  Theorem YhiB {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else record_offset row<>16/\record_offset row<>48) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yc6 s tx ->(forall off,off=16 \/off=48 ->Yj t tx off=Yj s tx off) ->Yc6 t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QWu.YmC _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YpM _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhhk off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:if in_block then True else row<>spec).
{ destruct in_block;[exact I|].
intros E;subst row;destruct Nrow as[N1 N2];destruct Hoff as[E2|E2];rewrite E2 in Eoff;contradiction. }
assert(Sp:Yj s tx(record_offset spec)=Word(Yq kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(YclD t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YemR s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcDw.
Module QcDx.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT QN Qo9 Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeW QI0 QYd Qb4C Q57 Qfi Qb4B QdZ QeJ Qb4A QbL1 QbL2 QbL3.
Import words alignment.
Import Qawb Qg0 Qau Qa7 Qar QlK Qdr Q5K QDN QFr QQ QN QT QJ QU Qae Q2q QaL.
Import Parameters.
Import Qau Qoq Qa7 Qar Qae QJ QZ Qab QQ QN QT QU QaP.
Import QAt QaL QaC QHM QbS QI0 Q9D QdZ QYd QpU QbL4 QbL5 QbL6 QkZ Q2C QbL8 Qb4D QcD7 Qk3 QRE.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YhiC {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yxn s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yxn t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemI s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(Yeoq s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybj s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YemH s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YV8 t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwD s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 QdC Qa7 QbA QbS Qbh QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qa0 QaT Qbh Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QDj Qat Qaa Qa0 Qbh QbA QaT QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ QBq QbS.
Import Qfi Qdr QaT Qa0 QaP.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QaQ QSM QjA QgI QU QQ QZ Qae QhS Qaa Qad QT Qa6 QaZ Qao Qbb Qgv Qab Qa7 Qau QaL QXi Qha QaC Qbh Qct Qar QcD8 QcD7 QbLJ QbKY QrW QbLN Q70 QjQ QbA QpU QYd QdC Qcy Qbi Qcv Qk3 QTP QcDi QcDg.
Open Scope N_scope.
  Lemma YhiD {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yj s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yj s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem YhiE {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhh2 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(Yhhq t top0 top Ht0 Ht)as E0;subst top0.
destruct(YfnJ s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhhq s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhhq s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(Yhhq t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yj in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YA;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya8 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(Yhhq s h1 hp Hs1 H)as Ea;pose proof(Yhhq t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhhq s h hp Hh2 H)as Eh;subst h.
destruct(YhiD s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa Qde Qbk.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QZ QU QgU QbX Qab Qau Qfq QdC Qa7 QbA QbS QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qbk QaT Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 Qde QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QDj Qat Qaa Qde QbA QaT Qbk QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT QaP.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QSM QjA QU QZ QhS Qa6 QaZ Qao Qbb Qgv Qau QXi Qha Qa7 Qct Qar QcQ QbW Qfi QaQ QaC QaL Qat QbS Qab QgI QT Qad Qae QhC QQ QcD8 QcDx Qb7r Qjc QbLJ QrW QbLN Q70 QjQ QbA QpU QYd QdC Qcy Qbi Qcv Qk3 QTP QDj Qde Qbk Qaa QcDy QcDi QcDg.
Open Scope N_scope.
  Lemma YhiF spec:List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem YhiG {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yj s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhiC s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YHv(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(YdZ s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(YeyB s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhhq s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(Yhhq t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(YhiF spec Bin)as Off.
unfold Yj in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yq mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhhq s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(Yhhq s h1 hp Hs1 H)as Ea;pose proof(Yhhq t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhhq s h hp Hh2 H)as Eh;subst h.
destruct(YhiD s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qlf QJ Q6q QT.
Import lemmas.
Import QT Qab QJ Qau QiQ.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT.
Import SiteTracker ProtectedGlobal.
Import QZA.
Import QjA Qa6 Qbb Qgv.
Import QXi Qha QGV QSM Qlf QT QhS Qeg QJ Qms Qhi Qgq Qj0 Qab Qh8 Qau QaP Qa7 Qao.
Import Parameters.
Open Scope N_scope.
  Lemma YhiH {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YiQ s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf QZ QJ Q6q QT.
Import lemmas.
Import QT Qab QJ Qau QiQ QZ.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ QgU QbX Qab Qau Qfq Qa7 Qbh QaC Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf Qat Qbh QaT.
Import Qdr Qau Qa7 QJ QZ Qab QT QaP.
Import QaC QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT QaP.
Import SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QSM QjA QZ QhS QT Qa6 QaZ Qao Qbb Qgv Qab Qa7 Qau QXi Qha QaC Qbh.
Open Scope N_scope.
  Lemma YhiI {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yj s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yj s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 QdC Qa7 QbA QbS Qbh QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qa0 QaT Qbh Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QDj Qat Qaa Qa0 Qbh QbA QaT QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ QBq QbS.
Import Qfi Qdr QaT Qa0 QaP.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QaQ QSM QjA QgI QU QQ QZ Qae QhS Qaa Qad QT Qa6 QaZ Qao Qbb Qgv Qab Qa7 Qau QaL QXi Qha QaC Qbh Qct Qar QcD8 QcD7 QbLJ QbKY QrW QbLN Q70 QjQ QbA QpU QYd QdC Qcy Qbi Qcv Qk3 QTP QcDg QcDm.
Open Scope N_scope.
  Lemma YhiJ {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yj s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yj s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem YhiK {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhh2 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(YvO t top0 top Ht0 Ht)as E0;subst top0.
destruct(YfnJ s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvO s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvO s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YvO t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yj in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YA;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya8 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvO s h1 hp Hs1 H)as Ea;pose proof(YvO t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvO s h hp Hh2 H)as Eh;subst h.
destruct(YhiJ s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa Qde Qbk.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QZ QU QgU QbX Qab Qau Qfq QdC Qa7 QbA QbS QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qbk QaT Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 Qde QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QDj Qat Qaa Qde QbA QaT Qbk QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT QaP.
Import QGV QOa SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QSM QjA QU QZ QhS Qa6 QaZ Qao Qbb Qgv Qau QXi Qha Qa7 Qct Qar QcQ QbW Qfi QaQ QaC QaL Qat QbS Qab QgI QT Qad Qae QhC QQ QcD8 QcDx Qb7r Qjc QbLJ QrW QbLN Q70 QjQ QbA QpU QYd QdC Qcy Qbi Qcv Qk3 QTP QDj Qde Qbk Qaa QcDg QcE2 QcDm.
Open Scope N_scope.
  Lemma YhiL spec:List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem YhiM {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yj s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhiC s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YHv(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(YdZ s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(YeyB s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvO s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(YvO t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(YhiL spec Bin)as Off.
unfold Yj in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yq mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvO s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvO s h1 hp Hs1 H)as Ea;pose proof(YvO t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvO s h hp Hh2 H)as Eh;subst h.
destruct(YhiJ s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcE3.
Module QcE4.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ QZ QU Qaa Qfj Qbk.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QZ QU QgU QbX Qab Qau Qfq Qa0 Qa7 QbS Qbv QaC QaL Qae Qaa Qar Qao Qb1 QhX.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 Qbk QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qb1 Qbv Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QhX Q5a Qfj Qat Qaa Qa0 QaT Qbk.
Import Qfi QgI Qdr Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaL QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import QbS.
Import Qfi Qdr QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import QZA Qbk.
Import QjA QgI Qa6 QaZ Qbb Qgv.
Import QXi Qha QGV QSM Qlf QaQ QT QU QQ Qad QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab Qh8 QZ QaL Qau QaP QaC Qa7 Qct Qar Q5a Qfj Qb1 Qbv QhX Q70 QjQ Qao Qaa.
Import Parameters.
Import Qv4 Qb4G Q7z QcDw QcE3 QcE2 QcDm.
Open Scope N_scope.
  Lemma YhiN {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YiQ s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
Qed.
Lemma YhiO {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):YZ s bs tx msg f g P ->YZ t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->YZ t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Theorem YhiP {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64)(sz:N):YH child ->memaddrs t=memaddrs s ->be t=be s ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) -> (forall x,YcJ key sz x ->exists b len,Kx b len/\YA b len x) -> (forall Kx':word 64->N->Prop,YZ s bs tx msg fence first(fun b len=>owns b len \/Kx' b len) -> (forall x,YcJ key sz x ->exists b len,Kx' b len/\YA b len x) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbG s msg ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx' b len) /\ (forall b len a,owns b len \/Kx' b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2)) -> (YZ s bs tx msg fence first owns ->Yj t tx 32=Yj s tx 32 ->storage_before s tx fence ->storage_before t tx fence) -> (YZ s bs tx msg fence first owns ->(forall off,off=16 \/off=48 ->Yj t tx off=Yj s tx off) ->Yc6 s tx ->Yc6 t tx) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Fr Dm Bm KR Sub QK Step StepS StepR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(YZ s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvO s x y Hx Hy);lia).
pose proof(YhiO s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrg s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(YdZ s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcJ key sz x ->exists b len,(Kx b len \/mtrR b len) /\YA b len x).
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
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YA;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(YhiN t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[apply(StepS RTs);[|exact StS]|apply(StepR RTs);[|exact RdS]]].
2:{ unfold Yj;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YA;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yj;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YA;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(YdZ t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(YhiO s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhiJ s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yj s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf5t s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yj in*;rewrite(Mw off Off);exact Sw.
- exact(YeM s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(YdZ t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
Theorem YhiQ {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin OffIn Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhiP head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>YhiK s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin OffIn Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yep0 s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;discriminate)Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>YhiB s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;split;discriminate)Slot M T Kk V Run S0 P0)).
Qed.
Theorem YhiR {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaJ]) ->Yj s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Bin Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhiP head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>YhiM s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Bin Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yep0 s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>YhiB s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0)).
Qed.
End QcE4.
Module QcE5.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU QZ QQ QJ Q6q QT.
Import lemmas.
Import QT QQ Qaj Qab QJ Qau Qar QiQ QZ QU.
Import alignment.
Import Qay.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QZ QU Qaj QgU QbX Qab Qay Qau Qfq Qa0 Qa7 QbA QbS QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QKk QcQ QEz Qdr QDu Qez QFV QjH QbA Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz Qaj QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qa0 QbA QaT.
Import Qfi QgI Qdr Qau Qa7 Qar QJ QZ Qab QQ QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import QbS.
Import Qfi.
Import SiteTracker ProtectedGlobal.
Import QZA.
Import QjA Qgv.
Import QXi Qlf.
Import QhS Qeg Qms Qgq Qj0.
Import QjH Q5a QjQ Qao.
Import Qat Qp8.
Import Qb2u.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI.
Import QaQ Qez Qab QU QZ Qh8 Qhl QaX Qct.
Import QSM QGV Qaj QbJ Qbb Qay Qha.
Import Qa7 QaC Qau QaT QbA Qa0 QQ Qar QcQ QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS Qadt.
Import Qez QcQ QjH Qha QbA.
Import QAn.
Import Qay QQb.
Import QaQ QaC Qa0 Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qar QZ Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import Qa0 QaC QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 Qay QgA QmF QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU QZ Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qcw.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QbCm Qarf Qet QqB QbDQ Qom.
Import QbDU QV5.
Import QdP Qp5.
Import QfC.
Import Q4O.
Import QyQ Qer Qvv.
Import QPh.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhC Qjd Qjt Qaqt.
Import QhK QjS QAk Qkh QgU QbX Qfq Qct Qez QjH QQb QAn Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QbA Qa0.
Import Qa6 QbY QSX.
Import QbO Qbr QaT Qha QUg Qyl QOH QQg QcF QbKS QaC Qat Qfx Qbs QaI Qfp Qhl QcQ Qay QSD.
Import QSM QWs Qfi QgI QaQ QjA QcK Qb0l Qb3g Qbb QjQ QbS QaN.
Import ProtectedGlobal.
Import Q5a Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker QU QZ.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 Qdu QpX Qaj QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q QbA Qke QSM QGV Qay Qc4 Qat.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf Qct QZA QaC Qau Qa0 QaT Qa7 QbS QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI QWs QcK Qb0l QcQ Qhl QJ QaP QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QZ Q5a Qez Qv4 Q7z QcDn QcE4.
Open Scope N_scope.
  Theorem YhiS {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n(YD bs)+64<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 40 "k",s)=(None,t) ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Hi Pre Ord Kw Run KR watch J Js.
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as(h1&os&fs&ws0&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fs _ Tl Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)(YD bs)(proj1 M)Gts Slot Kw Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Se:Yj en tx 40=Word(Yq item))by(change(Yj(Yl en)tx 40=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(EqE:Yx en=Yx s)by exact(f_equal(fun x=>(memory x,globals x))Entry).
destruct(Yhi0 head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Ord EqE(f_equal memaddrs Entry)(f_equal be Entry)(conj Js KR))as(Je&KRe).
set(Kx2:=fun(b:word 64)(len:N)=>Kx b len \/(b=YD bs/\len=64)).
assert(KR2:YZ en bs tx msg fence first(fun b len=>owns b len \/Kx2 b len)).
{ refine(YdZ en bs tx msg fence first _ _ _ KRe).
intros b len[O|[Kb|(-> & ->)]];[left;exact O|right;exact Kb|left;exact OwnKb]. }
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(QK2:forall x,YcJ(YD bs)52 x ->exists b len,Kx2 b len/\YA b len x).
{ intros a(j&Jj& ->);exists(YD bs),64;split;[right;split;reflexivity|].
unfold YA;rewrite(Yov(YD bs)52 j ltac:(pose proof(w2n_lt tx);lia)Jj).
assert(Al:aligned 3(YD bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YD bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YD bs))8 ltac:(discriminate));lia. }
destruct(YhiQ head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx2 bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 40 52 56 8)(Yq item)(YD bs)(n2w 1)rv Me Fr KR2 Sub Member ltac:(cbn;tauto)Se Fit QK2 T K V Body Je)as(Jf&KRf).
assert(KRf1:YZ fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(YdZ fin bs tx msg fence first _ _ _ KRf).
intros b len[O|Kb];[left;exact O|right;left;exact Kb]. }
pose proof(YI _ _ _ _ Body Me)as Mf.
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))Exit).
exact(Yhi0 head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mf Pre Ord EqX(f_equal memaddrs Exit)(f_equal be Exit)(conj Jf KRf1)).
Qed.
End QcE5.
Module QcE6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdC Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq QbM Qa0 QdC Qa7 Qbh QaC QaL Qae Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qeo Qeh Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QbM QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi QaC Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qey Qat QbM Qa0 Qbh QaT Qbk QbW.
Import QgI Qeh Qdr Qau Qa7 Qbi Qar Qae QJ Qad Qab QQ QT QaP.
Import QaL QaC Qcy QRE QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import QMw.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QRE QgI Qeh QbKv Qcy QQm Qcv.
Import QbMw Qeo Qbb QaC Qbk Qbh QaL Qey Qbi QT QJ QQ Qae Qad Qab Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QSM QdC QbM QcDA QcDi.
Open Scope N_scope.
  Lemma YhiT {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhh6 X hp kb) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yftv X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(YnP t h0 dir parts records zones Dir b len P))).
Qed.
Lemma YhiU {F}(t:state 64 F)bs tx msg owns X hp kb:YjX t bs tx msg owns(Yhh6 X hp kb) ->YjX t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YA in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma YhiV {F}(t:state 64 F)top X hp kb:Y72 t top(Yhh6 X hp kb) ->Y72 t top X.
Proof.
intros C ix N R b len S;apply(Yftv X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcF t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem YhiW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbG s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->YjX s bs tx msg owns X ->Y72 s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbG t msg/\ YjX t bs tx msg owns X/\Y72 t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(Yhhq s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya8 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yue s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhh6 X hp kb).
assert(RCY:Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(Yhhq s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(YnP s hp dir parts records zones Dir b len P))). }
assert(CovY:YjX s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(Yhhq s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YA;lia. }
assert(IxY:Y72 s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcF s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YA b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YA in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfoF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(YhiT t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(YhiU t bs tx msg owns X hp kb Covt).
- exact(YhiV t top X hp kb IxCt).
Qed.
Theorem YhiX {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbG s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbG t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(Yhhq s h hp H0 H)as E;subst h.
destruct(YhiW s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YxZ s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydn s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcE6.
Module QcE7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdC Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq QbM Qa0 QdC Qa7 Qbh QaC QaL Qae Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qeo Qeh Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QbM QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ Qcv QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi QaC Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qey Qat QbM Qa0 Qbh QaT Qbk QbW.
Import QgI Qeh Qdr Qau Qa7 Qbi Qar Qae QJ Qad Qab QQ QT QaP.
Import QaQ QaL QaC Qcy QRE QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import QMw.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QRE QgI Qeh QbKv Qcy QQm Qcv.
Import QbMw Qeo Qbb QaC Qbk Qbh QaL Qey Qbi QaQ QT QJ QQ Qae Qad Qab Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QSM QdC QbM QcDA QcDm.
Open Scope N_scope.
  Lemma YhiY {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhh6 X hp kb) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yftv X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(YnP t h0 dir parts records zones Dir b len P))).
Qed.
Lemma YhiZ {F}(t:state 64 F)bs tx msg owns X hp kb:YjX t bs tx msg owns(Yhh6 X hp kb) ->YjX t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YA in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhia {F}(t:state 64 F)top X hp kb:Y72 t top(Yhh6 X hp kb) ->Y72 t top X.
Proof.
intros C ix N R b len S;apply(Yftv X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcF t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhib {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbG s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->YjX s bs tx msg owns X ->Y72 s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbG t msg/\ YjX t bs tx msg owns X/\Y72 t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YvO s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya8 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yue s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhh6 X hp kb).
assert(RCY:Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YvO s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(YnP s hp dir parts records zones Dir b len P))). }
assert(CovY:YjX s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YvO s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YA;lia. }
assert(IxY:Y72 s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcF s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YA b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YA in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfoF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(YhiY t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(YhiZ t bs tx msg owns X hp kb Covt).
- exact(Yhia t top X hp kb IxCt).
Qed.
Theorem Yhic {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbG s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbG t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YvO s h hp H0 H)as E;subst h.
destruct(Yhib s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YxZ s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydn s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
Lemma Yhid {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:YZ s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YvO s h hp Ptr H)as E;subst h.
unfold YiD in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcE7.
Module QcE8.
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
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QgU QbX Qab Qay Qau Qfq Qa7.
Import Qar QaL Qbs QZ Qaa QhX Qfj QjI Qb1 Qbv Qao.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf Qad Qae QZ QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qab QJ Qau QiQ QZ QjI Qfj Qbv QaL Qae Qaa Qar Qao Qb1 QhX.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat Qay QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA QDr Qb1 Qbv Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker QjI.
Import Qab QaQ QQ Qfj.
Import Qiq QSz QaP QaT QjZ QCy QRp QaL Qar Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf QhX Q5a Qfj Qat Qaa QaT QbW.
Import Qfi QgI Qdr Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QaP.
Import QaQ QaL Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import Qfi.
Import Qk3.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI.
Import QaQ Qab Qaa QZ Qh8 Qhl QaX.
Import QSM QGV QbJ Qbb QhH Qay Qha.
Import Qa7 Qaiu Qfj Qau QaT QQ QaL Qae Qad Qar QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qfj Qadt.
Import Qha.
Import Qbv.
Import QhH.
Import Qb1 Qay.
Import QaQ Qau Qa7 QjI.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import Qbs.
Import QaL.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb Qao Qar QZ Qa6 Qaa QT Qnr QaZ QQ Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QaL QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr.
Import Qxp Qjt Qjd QjS.
Import Qn2 Qb1.
Import Q8R QaQ QZ6 Qay QgA QmF QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QaZ QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qaa QZ Qao QQ Qbv Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo Qpc.
Import Qcw.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QbCm Qarf Qet QqB QbDQ Qom.
Import QbDU QV5.
Import QdP Qp5.
Import QfC.
Import Q4O.
Import QyQ Qer Qvv.
Import QPh.
Import QD2 Qr6.
Import QhS Qgv.
Import QaP QXi QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhC Qjd Qjt Qaqt.
Import QhK QjS QAk Qkh QgU QbX Qfq QhH Qa3 QnV QaZ QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QbY QSX.
Import QbO Qbr QbA8 Qn2 Qfj QaT Qha QUg Qaiu Qyl QOH QQg QcF QbKS Qat Qfx Qbs QaI Qfp Qhl Qay QSD.
Import QaL QSM Qk3 Qb1 Qbv QWs Qfi QgI QaQ QjA QcK Qb0l QbW Qb3g Qbb QaN.
Import ProtectedGlobal.
Import Q5a QhX Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qad SiteTracker Qae Qaa QZ.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qay Qc4 Qat QhX.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA QaL Qau QaT Qa7 Qb1 Qbv Qk3 QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI Qad Qae Qaa QWs QcK Qb0l Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QZ Q5a QbI1 Qaiu QhH Qv4 Q7z QcDv QcE7 QcDm.
Open Scope N_scope.
  Lemma Yhie {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbW s msg 152 ->YbW s msg 160 ->w2n(YD bs)+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->YbW t msg 152/\YbW t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 KT Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yo;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yq a))in Sa;change(Yj s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yq r) ->(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf5t s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in*;rewrite Keep;[exact Sr|rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
right;rewrite Yo by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(YeM s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjf s hp r b0 len T Seg)as Hb.
pose proof(Ap(YD bs)64 b0 len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg)as Sep.
apply Keep;[lia|unfold YU in Sep;destruct Sep;[right|left];lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
Theorem Yhif {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->w2n written<=w2n second ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n(YD bs))52 ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gl Dm Bm Around KR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(Yhic s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhid s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a Ho))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply Around;right.
pose proof Fr as(Lo2&Hi2&_);change(2952790016<=w2n child)in Lo2;change(w2n child+280<=2965299200)in Hi2.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Around;right;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
2:{ exact(YfeA s t bs tx msg fence first _ KR(or_introl OwnKb)Lo Hi Gl Dm Bm Around). }
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n(YD bs)+52<=w2n a)by(intros ax Wax;lia).
exact(Yvn s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm(fun a Wa Ha=>Around a(or_intror(Ab a Wa)))Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm);[rewrite Gl;reflexivity|intros cS LoS HiS;apply Around;right;lia]|apply(YhiA s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi RdS H Ht(N.le_refl _)Dm Bm);intros ax Ha;apply Around;destruct Ha;[left|right];lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
split;[exact(YdZY s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR RM Lo Hi Gl Dm Bm Around)|].
split;[|exact(Yhie s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR hR RM HR W152 W160 Hi Dm Bm(fun a _ Ho=>Around a Ho))].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcE8.
Module QcE9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ QQv Qmc Qbb QaYY QTy Qyj Q9J Qay QDg Qaiy QtX Qaiz.
Import extra.
Import ffi.
Import QT QN QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC QbM Qa7 Qlf QaU Qoo Q6q Qab Qau QaD QiQ Qay.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal Qav.
Import Qak Qaj QQ QaX.
Import SourceSemantics.
Import QaT Qfl QeM QU Qax Qac Qak Qaj QgU QaD QbX Qab Qay Qau Qfq QbM QdC Qa7 QbS Qgg Qbh QaC Qao.
Import asm.
Import Qj6 Qke Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import QaU Qak Qbj Qac.
Import Qaj Qbf Qul PlacedSites.
Import Qa6 RunInvCont.
Import QfH SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qax SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKw Qhl Qbc Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QKk QHY Qxa QEz QGs Qdr QDu Qez QaT Qbh Qau QK5 QaN QaX Qfl QeM QgU QbX QbM QdC Qa7 Qi9 Qho QlI QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 QcW Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qav.
Import Classical.
Import Qd8 QbJ Qkz QeN Qom.
Import QoA Qbf QDr Qn5 QLG QDO Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import QaD.
Import Qiq QSz Qaj QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qbc Qav Qb14 Qb16 Q7X Qc4 QaN Qax Qak QiG Qlf Q5a Qat QbM Qbh QaT.
Import Qfi QgI Qdr Qac Qau Qa7 QauH Qi9 QJ Qab QQ QN QT QU QaP Qgg.
Import QaQ QaC QbS QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import QbS.
Import Qfi.
Import SiteTracker QaU ProtectedGlobal Qak.
Import QZA.
Import QjA Qgv.
Import QXi Qlf.
Import QhS Qeg Qbc Qms Qgq Qj0 Qh8 Qgg.
Import QUq Q5a Qao.
Import Qat Qac QauW Qp8 Qxa Q6h QPP Qez Qb2u.
Import QU Qa6 QlW Qax QqB QaD QaP Qab Qhi.
Import Qars.
Import QatT QuH Qd8 Qaj Qdr QBq QgI.
Import Qay Qbb.
Import QaQ QeM QaNo QMd QaNp Q9r QaNr QaNs.
Import Qi9 Qmc.
Import QSM QdC QbM QGV Qha.
Import Qa7 Q8w QtX Qbh QgN QTf QajI QaC Qau QaT QQ Qho QlI QT QJ QN.
Import Ast HostMemory.
Import Qa3 QnV QcW Qbj.
Import QK1 QIs QbS Qgg Qadt.
Import Qez Qha.
Import QUq.
Import Qaix Qay Q7n.
Import QajN Q2Z Qaiy QajX QaQ Qbh QaC Qau Qa7 QSv QajA Q8w.
Import QaT.
Import Qajf Qb9m Qbs.
Import QgN QxN QtX QTf QajJ Qb9i Qb9o QaD QMd Q44 Q3K Qyj.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qav Qak Qc4 Qke Qax QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qd8 Qa6 QN QT Qnr Qbc QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QaC Qbh QUR.
Import QhC Qlf QiQ Qom.
Import QkD.
Import QDw Qkh QaR QRx QvN.
Import Qbr.
Import Qb4U Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 Qay QgA QmF QV5.
Import SiteTracker.
Import QGI QuH.
Import Qav.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QfH QeN Q1B.
Import QbF4 QaD Qbj.
Import QO2 QPC Qof Qsu QbJ Qak QBm Qcw Qr6 QUU Qa5 Qab.
Import QaU Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import Qbf QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qax Qdu QkI QfJ Qwf QN QT QU Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qcw.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QbCm Qarf Qet QqB Qd8 QbDQ Qom.
Import QbDU QV5.
Import QdP Qp5.
Import QfC.
Import Q4O.
Import QyQ Qer Qvv.
Import QPh QPp QbAX Q0O QBW.
Import QUA QD2 Qr6 QGI.
Import QuH QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhC Qjd Qjt Qaqt.
Import QhK QjS QAk Qkh Qfl QeM QgU QbX Qfq Qi9 Qez Qho QlI QUq Qaix Q7n Q2Z QxN QajN Qa3 QnV QcW Qgg QK1.
Import QIs.
Import Qbc Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QTf QgN.
Import Qoo Qa6 QbY QSX.
Import QbO Qbr QyO QaT QSv QTY QtX Qajx Qha QUg Q8w Qaiz Qmc Qyl QOH QQg QcF QbKS QaC Qat Qfx Qbs QaI Qfp Qhl Qay QSD.
Import QSM QWs Qfi QgI QaQ QjA QcK Qb0l Qbh Qb3g Qbb QbS QaN.
Import ProtectedGlobal.
Import QaD Q5a Qxe Qbf Qnr Q7X QGV Qlf QbM Qau Qa7 QbJB Qab Qbj QFK QdC QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qac SiteTracker Qak QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qax Qc4 Qav Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QdC QiQ Qgg Qke QSM QGV Qay Qc4 Qat QaD.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA QaC Qau QaT Qa7 QbS Qav QFK Qxe QaMp Qax QQ Qdu QaQ QjA Qfi QgI QbM Qbh Qac QWs Qbf Qbj QcK Qb0l Qak Qhl QJ QaP QfH QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao Q5a Qez Q2Z Qoo QaU Q6q Qv4 Q7z QcE5 QcDn QcE8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem Yhig {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run watch J Ps.
pose proof(fun x y Mx Eq Dm Bm Px=>@Yhi0 _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm Px)as Same.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t M Data D B Ps).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Pe:J en/\YZ en bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(Same s en M Before _(reached_byte_order _ _ _ _ At)Ps).
rewrite(proj2 Me);exact(eq_sym(proj2 M)). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>set(ent:=entry)in*end.
assert(Sk:FLOOKUP(globals ent)(strlit "sk_buf")=Some(ValWord(YD bs)))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YD bs)));rewrite Ge;exact Buf).
pose proof(YQV ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=YD bs)by(now injection Id).
destruct(YjL ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around).
assert(Ment:mapped ent)by exact Me.
pose proof(Same en ent Me eq_refl eq_refl eq_refl Pe)as(Jent&KRent).
destruct(evaluate_invariants _ _ _ _ Make)as(Dz&_&Bz&_).
destruct(Yhif head ent z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ment Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gz Dz Bz Around KRent Jent)as(Jz&KRz).
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mz:mapped z)by exact(YI _ _ _ _ Make Ment).
assert(Mu:mapped u)by exact Mz.
pose proof(Same z u Mz eq_refl eq_refl eq_refl(conj Jz KRz))as(Ju&KRu).
assert(Key:Ya u(strlit "k")(YD bs))by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(YhiS head u mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu Fr Sub OwnKb Hi Pre Ord Key Write KRu Ju)as(Jm&KRm).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(Same mid t Mm All D B(conj Jm KRm)).
Qed.
Theorem Yhih {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)r:mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->evaluate(getcode,s)=(r,t) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Good watch J Ps.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(Yhig head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR rv M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Ps).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(Yh guestFn_get_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaS Y8o Ypr dispatch_nonfee_closed(Yh guestFn_get_code)s(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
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
Import QaU Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qaa QaN Qab QJ QG QQ QN QT Qac QaI Qfp Qah ProtectedGlobal Qa2.
Import Qhl QZH QSD QPk QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qac QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qb1 Qa7 Qao Qbv.
Import panSem.
Import QGV Qau Qa7 Qlf QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau QiQ Qbv Qaa Qao Qb1.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qah Qeg Qgq Qof QhK QAU QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QdH QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qa2.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qb1 Qbv Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 QJ Qab QQ QG QN QT QaP.
Import QaQ Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK QdH Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa2 QPk Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a QVq QWu Qh8 Qhl.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X QGV Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qac SiteTracker Qaa Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qah Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA Qau QaT Qa7 QbMy Qch QWu Qb1 Qbv Qk3 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI QG.
Import QhK QFK Qxe QaMp QPk QQ Qdu QaQ QjA Qfi QgI Qaa Qac Qah QWs QcK Qb48 QAU Qb0l Qhl QaU QJ QaP QN QT Qab.
Import ProtectedGlobal.
Import Qao QcD6 QZH QbN4 QdH Qa2 QcDf Qv4 Q7z QcDh.
Open Scope N_scope.
  Theorem Yhii {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)(set_locals ls(dec_clock x)) ->QJ.entry_call x(strlit "acct_empty")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YZ(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Enter Run Fin KRw Fr Pre Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct(YcN x t(strlit "acct_empty")args _ ls rt o Cx ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Y28(w2n hp)_ t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
destruct(Y27 _ t _ Me(ex_intro _ hp(conj H Al))Run I)as(h2&Hp2&At).
rewrite Ht in Hp2;injection Hp2 as<-.
pose proof(YX4 _ t hp v Me H Cap Run)as Keep.
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals(set_locals ls(dec_clock x)))key).
{ intros key K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbP key _(YbL key 5)(Yh guestFn_acct_empty)(Keys key K)_ t _(proj1 Me)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmC _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YTO input ctxt s0 k _ t _ v D Re High Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAc _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYr _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhhp _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YmC _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEA.
Module QcEB.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU QQ QJ QaU Q6q QT.
Import lemmas.
Import QT QQ Qab QJ Qau Qar QiQ QU Qbk.
Import alignment.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qaq.
Import SourceSemantics.
Import Qbk QaT QG Qdo QU Qac QgU QbX Qab Qau Qfq Qa7 QbS QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaq Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qdo Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qbk QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QdH QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qaq QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat QaT Qbk.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ Qab QQ QG QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import QZA.
Import Qgv.
Import QXi Qha.
Import QhS Qms Qgq Qj0.
Import Q7y.
Import Qyl QOH QQg QcF QbKS Qat Qfx Qbs QaI Qfp QSD.
Import QWs Qfi QjA QcK QdH Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC Qbk QaQ Q5a Qh8 Qhl Qdo Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qaq Qac SiteTracker Qch QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 QG Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf Qct QZA QaC Qau QaT Qa7 QbS Qch QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI QG.
Import QhK QFK Qxe QaP QaMp QaU QJ QQ Qdu QaQ QjA Qar Qfi QgI Qac QWs Qaq QcK Qb0l QU QT Qab.
Import ProtectedGlobal.
Import Qao QcDF QdH Qdo Qhl Qv4 Q7z QcE4.
Open Scope N_scope.
  Theorem Yhij {F}{Ex:word 64->N->Prop}(root:prog 64)(head en u z:state 64 F)q xs b ls rt r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64):YhhE root ->mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) ->reached root en q u ->YN q(strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,z) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock u)) /\YZ(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J z/\YZ z bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src M Addr Fr Sub Fit QK At Here Enter Run Fin watch J(Js&KR).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_htab_set)in Id;subst b.
destruct(YcN u z(strlit "htab_set")xs _ ls rt r(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof(YbI _ en q u _ xs _ ls rt At Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mc.
destruct(YhhH _ en _ Src(proj1 M)Inside)as(field&holder&tab&k&Fd&E).
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
destruct Fd as[->| ->];unfold YEK in E;cbn[YV6]in E;destruct E as(G&_&Slot&T&Kk&V).
- rewrite Gts in G;injection G as<-.
pose proof(YhhG _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(YhiQ head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 8 20 24 32)tab key(n2w 1)v Mc Fr KR Sub ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit QK T Kk V Run Js).
- rewrite Gbs in G;injection G as<-.
pose proof(YhhG _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(YhiR head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR YaJ tab key(n2w 1)v Mc Fr KR Sub ltac:(apply in_or_app;right;left;reflexivity)Slot Fit QK T Kk V Run Js).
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
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qaa QaN QY Qab QJ QG QQ QN QT Qac QaI Qfp Qah ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaN Qc4 Qd4 Qdn ProtectedGlobal.
Import Parameters.
Import Qa8 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QgU Qan QbX Qab Qau Qfq QbM.
Import Qbs Qaa Qb1 Qa7 Qaq QcR Qao Qbv.
Import panSem.
Import QGV Qau QbM Qa7 Qlf QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT QQ Qab QJ Qau QiQ Qbv Qaa Qao Qb1.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QaU Qaq Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qd4 Qc4 QG Qdn QKw QC4 Qhl QGf Qan Qah Qa8 Qcm Qeg QcR Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QbJ Qkz QeN Qom.
Import Qcm Qan QoA QDr Qb1 Qbv Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ Qa8 QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qdn Qd4 Qc4 Qcm QaN QiG Qlf Q5a Qat QbM Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 QJ QY Qab QQ QG QN QT QaP.
Import QaQ Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a QVq Qh8 Qhl.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X Qaw QGV Qlf QbM Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qd4 Qc4 Qdn QG Qan Qah Qcm Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Qke QSM QGV Qaw Qah Qat QdP Qp5 Qa6 QlW.
Import QjF QfC Q5a Qao QqW QeN QaN QpX Qlf Qac Qab QcK QZA QaQ Qau QaT Qa7 QbMy QU5 QbM Qch Qb1 Qbv Qk3 Qa8 Qbb.
Import QGf ProtectedGlobal.
Import Q6q QaU.
Import SiteTracker Qxe.
Import QT QN QJ QG QQ QY Qc4 Qdn Qd4 Qaq Qcm Qan Qaa QhK QaP Qagm.
Import QbN4 QbKQ QbN7 QbIO QbKO QC4 QcR QcDf Qv4 Q7z QcDh QcDm.
Open Scope N_scope.
  Theorem Yhik {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ywv(set_locals ls(dec_clock x)) ->reached YeB st Ywv(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall v,reached(Yh guestFn_ws_get_account_optional)(set_locals ls(dec_clock x))YLh v ->Yb5 v Yc2 Yc1 YG) -> (forall cell,w2n bsF<=w2n cell ->Yj9(Ylb(w2n cell+8))(set_locals ls(dec_clock x)) ->YfmX(set_locals ls(dec_clock x))cell) ->YZ(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys KL Dec KRw Hc Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ywv)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YQC _ _ _ _ Re)(Yab _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydn _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yq(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfg9 _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1d o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfuG _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Fl8:Yj9(Ylb(w2n a+8))(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoN:w2n nib+64<=w2n a)by lia.
exact(Yfmc _ t a nib o(proj1 Me)LoN LoS(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))Fl8 KL(Dec a Lo Fl8)Run Fin). }
pose proof Hc as Cw.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(RTk:YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ destruct(YAc _ bs tx msg fence first hp _ KRw H)as(oK&fK&wK&BlK&TlK&WlK&GK&FrG).
apply(FrG t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYr _ bs tx msg fence first hp _ oK fK wK KRw(or_introl Pre)H GK a C)as(Lo&Hi).
exact(Band a Lo Hi). }
refine(conj _ RTk).
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhhp _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvO _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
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
Import QaU Qyl QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qad QaN QY Qab QJ QG QQ QN QT Qac QaI Qfp Qah ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import words.
Import QN QT QJ QaN Qc4 Qd4 Qdn ProtectedGlobal.
Import Parameters.
Import Qa8 QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac QgU Qan Qas QbX Qab Qau Qfq.
Import Qbs Qa7 QcR Qao.
Import panSem.
Import QGV Qau Qa7 Qlf Qad QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qd4 Qc4 QG Qdn QKw QBp Qhl QGf Qan Qah Qa8 Qyp Qw6 Qeg QcR Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ Qa8 QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qdn Qd4 Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw QGV Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ QY Qad Qac SiteTracker Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qd4 Qc4 Qdn QG Qan Qah Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM QGV Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QqW QeN QpX Qlf QcK QZA QaQ Qau QaT Qa7 Qch QGf Q6q.
Import SiteTracker.
Import Qagm.
Import Qbb.
Import Qf1 Qva.
Import QbIO.
Import QbKO QiY Qfx Qdn Qd4.
Import QaCl QbJ Qc4 Qa8.
Import Qan QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qab QaI.
Import Qac Qdu Qao Qw6 QFK Qxe.
Import Qhl QgU QaN QhK QT Qke QBp QaMp Qaw Qah QaP QQ QWs QcR Qaqz Qgq QJ QY QN QaU QG Qad QbKP Qyp Qas QbKQ.
Import Qao QbN8 QcDD Qyp Qv4 Q7z QcEC.
Open Scope N_scope.
  Theorem Yhil {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ywv(set_locals ls(dec_clock x)) ->reached YeB st Ywv(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy -> (forall v,reached Ywv(set_locals ls(dec_clock x))YwC v ->Y7 v) ->FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YZ(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ywv)in Id;subst b.
assert(Bs:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
pose proof(YZA input ctxt s0 k D)as Roots.
pose proof HJ as((_&_&Tb&_) &_);pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(Fl0:Yj9(Ylb 0)(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[lia|exact Cap]]).
assert(KL:=YfuH start _ M Bs Re).
assert(Nib:forall p u,reached Ywv(set_locals ls(dec_clock x))p u ->FLOOKUP(globals u)YQu=Some(ValWord nib))by(intros p u R0;exact(proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R0)))).
exact(Yhik input ctxt s0 k head x t child args Ywv ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib D Re Rst Room Sp Keys KL(fun cell _ Fl=>Yfmb start _ cell M Bs Roots Re Fl Arenas)KRw(YhhC start _ t child nib o 0 sp M Bs Roots Re Fr ltac:(lia)ltac:(lia)Nib Fl0 KL Spx SpC Arenas Run Fin)Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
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
Import Qyl Qaq QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qaq Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qaq SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC QqW QeN QpX Qlf QcK QZA Qau QaT Qa7 Q6q.
Import SiteTracker.
Import Qbb.
Import Qf1 Qva.
Import QiY Qfx.
Import QaCl QbJ Qc4.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qab QaI.
Import Qdu Qao QFK Qxe.
Import Qhl QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq Qaq QJ.
Import Qao QbKR.
Open Scope N_scope.
  Lemma Yhim q xs:YN q(strlit "ws_get_account_optional")xs ->Yfmd q=true.
Proof. destruct q;cbn[YN];try contradiction;intros[->_];apply bool_decide_spec;reflexivity. Qed.
End QcEE.
Module QcEF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qad QaN Qdj QY Qab Qaj QJ Qaf QG QQ QT QaI Qfp Qah Qai ProtectedGlobal.
Import Qhl Qan QSD QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qai.
Import words.
Import QT QJ Qaf QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Import lemmas.
Import Qaw Qaj QgU Qan Qas QbX Qab Qau Qfq.
Import Qbs Qa7 Qaq QcR Qao.
Import panSem.
Import QGV Qau Qa7 Qlf Qad QQ QJ QaU Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qaf.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw QBp Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QFY QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC Qcj QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qaf Qau Qa7 QJ Qad QY Qab QQ QG QT QaP.
Import QaQ QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw QGV Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qaf Qaq QY Qad SiteTracker Qch.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qan Qah Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM QGV Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QqW QeN QpX Qlf QcK QZA QaQ Qau QaT Qa7 Qch QGf Q6q.
Import SiteTracker.
Import Qagm.
Import Qbb.
Import Qf1 Qva.
Import QbIO QFY.
Import QbKO QiY Qfx.
Import Qcj.
Import QaCl QbJ Qc4 Qa8.
Import Qan QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qaj Qab QaI.
Import Qdu Qao Qdj QFK Qxe.
Import Qhl QgU QaN QhK QT Qke QBp QaMp Qaw Qah QaP QQ QWs QcR Qai Qaqz Qaf Qgq Qaq QJ QY QaU QG Qad Qas QbKQ.
Import Qao QbKR Qv4 Q7z QcEE QcED.
Open Scope N_scope.
  Theorem Yhin {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en x t depth after:state 64 HostMemory.HostMemory)q(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth root en ->reached YeB st root en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached root en q x ->YN q(strlit "ws_get_account_optional")args ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->YZ(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->lower<=clock t ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRw Enter Run Fin Time Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Bs:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
pose proof(YbI _ en q x _ args b ls rt At Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ywv)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _ Re Inside)as ReW.
pose proof(reached_trans _ _ _ _ _ _ Rst0 Inside)as RstW.
assert(Arenas:forall v,reached Ywv(set_locals ls(dec_clock x))YwC v ->Y7 v).
{ intros v Visit.
pose proof(Yw5 _ _ _ _ Visit)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yld YIj start v YwC lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M Bs U P eq_refl(reached_trans _ _ _ _ _ _ ReW Visit)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yfmf start after depth x child q(proj1 M)AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(Yhim q args Here))as(sp&Spx&SpC).
exact(Yhil input ctxt s0 k head x t child args Ywv ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib sp D ReW RstW Room Sp0 Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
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
Import QaU Qyl Qaq QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat QfD Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QaW QJ Qaf QG QQ QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan QSD QWs QbD QbS Qao Qxe Qlf Qbm QGV QFK QSM.
Import alignment.
Import QaW Qai.
Import words.
Import QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QgU Qan QbX Qab Qau Qfq.
Import Qbs QbS QaC Qa7 Qct Qaq QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QQ QJ QaU Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU QbD Qaq Qac Qaf.
Import Qbm Qaj Qbf Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QaW QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 QcY Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QU Qad QbJ Qkz QeN Qom.
Import Qan QoA Qbf QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QEc QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT Qawf.
Import Qfi Qb4A QgI Qdr Qaf Qac Q7V Qb4j Qau Qa7 Qar QJ Qad QY Qab QQ QG QT QU QaP Qb4k.
Import QaQ QaC QbS Qct Qb4l QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA QTP.
Import Qdj QbD QWs QSO Qfi QjA QfD QcK Qb0l Qb3g QjQ QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qbf Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB QcY Qgk Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qaf Qaq QY Qad Qac SiteTracker Qch QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qan Qah Qdu QpX Qaj QaU Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Qb7S QSM QGV Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QqW QeN QpX Qlf Qct QcK QZA QTP QaC Qar QaQ Qau QaT Qa7 QbS Qch QGf Q6q.
Import SiteTracker.
Import Qagm.
Import Qbb.
Import Qf1 Qva.
Import QbKO QiY Qfx.
Import QaCl QbJ Qc4 Qa8.
Import Qan QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qaj Qab QaI.
Import QbD Qac Qgk Qdu Qbf QcY Qbm Qao Qdj QFK Qxe.
Import Qhl QgU QaN QhK QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qaf Qgq Qaq QJ QY QaU QG Qad QbKQ.
Import Qom.
Import Qa6 Qbb Qgv.
Import QXi Qha QTP QGV QSM Qlf QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 Qct Qa7 Qau Q5a QjQ.
Import Q7y QaC QbS Qat QaT QaP.
Import QjA QfD Qar Qfi QgI Qah QWs Qb0l.
Import Qao.
Import Qhl.
Import Qdu QbD Qbf QcY Qaj Qab QY QJ Qaq Qbm QaU Qgk QQ QG Qaf Qac Qbs QcF QaQ QU QT Qad ProtectedGlobal QcK.
Import QcDF QcDE Qb3s QSO QaW Qv4 Q7z QcEA QcEB QcEF QcDn.
Open Scope N_scope.
  Theorem Yhio {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):YhhE root ->Ye9 Yl5(Yeo9 YhhD 7)root=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth root en ->reached YeB st root en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(root,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J en/\YZ en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src Checked D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(Yhi0 head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Leaves:forall q f xs u b ls rt o z,YhhD f=true ->reached root en q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,z) ->Yah o ->lower<=clock z ->Q call ->Q z).
{ intros q f xs u b ls rt o z Leaf At Here Enter call Ev Flow Cut Live.
unfold YhhD in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Setter|Empty]|Ws];apply bool_decide_spec in Setter||apply bool_decide_spec in Empty||apply bool_decide_spec in Ws.
- subst f;exact(Yhij root head en u z q xs b ls rt o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key Src Men Addr Fr Sub Fit QK At Here Enter Ev Flow Live).
- subst f;pose proof(YbI _ en q u _ xs b ls rt At Here Enter)as Inside.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cu.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct Live as(Jc&KRc).
exact(Yhii input ctxt s0 k head u z child xs _ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR D(reached_trans _ _ _ _ _ _ Re Inside)Enter Ev Flow KRc Fr Pre Ord Jc).
- subst f;destruct Live as(Jc&KRc).
exact(Yhin root input ctxt s0 k head en u z depth after q child xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib lower D AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRc Enter Ev Flow Cut Fr Own Pre BsA ArrF BsW Ord Jc). }
assert(Plan:Yea root en Q root).
{ apply(Y1B root en Q Yl5(Yeo9 YhhD 7)root Men Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Men At)as Ms.
exact(Same s z Ms(YdA no_reads YhD p Pure s z o(proj1 Ms)Ev)Dm Bm Live).
- intros site f args Good Here x body ls rt o z At Live Enter Ev Flow.
pose proof(YbI root en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YeoA root en Q lower YhhD Men Same Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x))(path_mapped _ _ _ _ Men At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
assert(Fl:YaZ r)by(destruct r;[exact Fin|exact I]).
exact(Plan en r t(reached_root _ _)Pen Run Fl).
Qed.
End QcEG.
Module QcEH.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qah Qg1 Qmo.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ Qfx QaI QJ QY Qa5 QaR Qab QU QaC.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import Qbr Qaq QaX Qcw Qeg.
Import SourceSemantics.
Import Qai.
Import QZ6 Qah QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QaU QbD Qaq QbCg.
Import lemmas.
Import QoA QbCm QiQ Q8W Qarf Qet.
Import QeN SiteTracker.
Import QbCs Qa5 Qbm QT QU Qgv QfC QaN QQ QqB Qbb.
Import ProtectedGlobal.
Import QN QaP Qad.
Import alignment.
Import Qan QeN.
Import ProtectedGlobal QiQ.
Import QmF QbD QY Qom QN QT QJ QG QQ QaT Qad Qab QU Qh8 Qhl Qct QaX Qar Qbf Qaj Qac QbJ Qbb Qay.
Import extra.
Import QT QN QY QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qlf QaU Q6q Qp6 QiQ.
Import QaW Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Qa8 QQ QY QaX Qad Qaq Qah QaT QG QU Qac Qaj QgU Qan QbX Qab Qay Qau Qfq Qa7 QbS QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU QbD Qaq Qac.
Import Qbm Qaj Qbf Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QaW QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 QcY Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qaq QbJ Qkz QeN Qom.
Import QoA Qbf QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qha.
Import SiteTracker.
Import Qa8 QEc.
Import Qiq QSz Qaj QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT Qawf.
Import Qfi Qb4A QgI Qdr Qac Q7V Qb4j Qau Qa7 Qar QJ Qad QY Qab QQ QG QN QT QU QaP Qb4k.
Import QaQ QaC QbS Qct Qb4l QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import QbS.
Import Qfi.
Import SiteTracker QaU ProtectedGlobal.
Import QZA.
Import QjA QfD Qgv.
Import QXi QTP Qlf.
Import QcY QhS Qeg Qms Qgq Qj0 Qh8.
Import Q5a QjQ Qao.
Import Qat Qac Qp8 Q47 Qb2u.
Import QU Qa6 QlW QqB QaP Qab Qhi.
Import QY Qars.
Import QatT Qaj Qdr QBq QgI QQm.
Import Qay Qbb.
Import QaQ Qct.
Import QSM QGV Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV QcY.
Import QK1 QIs QbS Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 QaYI QcR.
Import Qbs.
Import QbD.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah.
Import ProtectedGlobal.
Import Qaq QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb QU Qao Qar Qa6 QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QUR.
Import QDw.
Import QRx QvN.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F.
Import QEN Qa3D.
Import QPa.
Import Q8W Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import QdP Qp5.
Import QfC.
Import Q4O.
Import QyQ Qer Qvv.
Import QPh.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhC Qjd Qjt Qaqt.
Import QhK QjS QAk Qkh Qa8 QgU QbX Qfq Qct QcR Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QbY QSX.
Import QbO Qbr QaT Qha QUg Qyl QOH QQg QcF QbKS QaC Qat Qfx Qbs QaW QaI Qfp Qai Qhl Qay QSD.
Import QSM Qdj QbD QWs QSO Qfi QgI QaQ QjA QfD QcK Qb0l Qb3g Qbb QjQ QbS QaN.
Import ProtectedGlobal.
Import Q5a Qxe Qbf Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB QcY Qgk Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg Qp6.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qch QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 QG Qan Qah Qdu QpX Qaj QaU Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Qb7S QSM QGV Qay Qat QqW QeN QpX Qlf Qct Qp6 QZA QTP QaC Qau QaT Qa7 QbS Qch.
Import QFK.
Import QaQ QjA QfD Qar Qfi QgI Qb3s QSO QaW QcK Qb0l Qbm Qhl.
Import Qab.
Import Qao Q5a QcDC Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qgk QcY Qbf Qdu QbD Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq Qaq QJ QY QN QaU QG Qad QbKQ.
Import Qao Q7y QaC QbS Qat QaT Qar.
Import Qhl.
Import Qdu QbD Qbf QcY Qaj Qab QY QJ Qaq Qbm QaU Qgk QQ QG Qac Qbs QcF QaQ QU QN QT Qad ProtectedGlobal QcK.
Import QcDF QcDG Qb3s QSO QaW Qp6 QcDH Qv4 Q7z QcE9 QcEG QcDn.
Open Scope N_scope.
  Lemma Yhip {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->R t.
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
Theorem Yhiq {ExtraR:word 64->N->Prop} input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth(Yh guestFn_validate_authorization_checks)en ->reached YeB st(Yh guestFn_validate_authorization_checks)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written -> (forall p u,reached(Yh guestFn_validate_authorization_checks)en p u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YD bs))) ->evaluate(Yh guestFn_validate_authorization_checks,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J en/\YZ en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(root:=Yh guestFn_validate_authorization_checks)in*.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(@Yhi0 _ ExtraR head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Fl:YaZ r)by(destruct r;[exact Fin|exact I]).
assert(At0:reached root en(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail)en)by(unfold root;rewrite<-validate_shape;apply reached_root).
pose proof Run as Run0;unfold root in Run0;rewrite validate_shape in Run0.
refine(Yhip Q Same root en(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail en t r Men At0 _ Run0 Fl).
intros b ls rt Enter.
pose proof(YbI _ en _ en _ _ b ls rt At0 ltac:(split;reflexivity)Enter)as Inside.
assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yds en(strlit "get_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Men)Enter Lk eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
assert(Pcall:Q(set_locals ls(dec_clock en)))by exact(Same en(set_locals ls(dec_clock en))Men eq_refl eq_refl eq_refl Pen).
assert(Callee:forall o u,evaluate(Yh guestFn_get_account,set_locals ls(dec_clock en))=(o,u) ->Yah o ->Q u).
{ intros o u Ev Good.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yhio(Yh guestFn_get_account)input ctxt s0 k head _ u depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(YhhF _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Inside)(reached_trans _ _ _ _ _ _ Rst0 Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Good ltac:(lia)Pcall). }
split.
- intros v u z o Ev AtT Z Flow.
pose proof(Callee _ _ Ev I)as Qu.
pose proof(YI _ _ _ _ Ev(path_mapped _ _ _ _ Men Inside))as Mu.
set(e1:=set_var(strlit "a")v(set_locals(locals en)u))in*.
assert(Me1:mapped e1)by exact Mu.
pose proof(Same u e1 Mu eq_refl eq_refl eq_refl Qu)as Qe1.
assert(LeavesC:forall q f xs x b0 ls0 rt0 o0 z0,YhhJ f=true ->reached validate_tail e1 q x ->YN q f xs ->QJ.entry_call x f xs b0 ls0 rt0 ->let call:=set_locals ls0(dec_clock x)in evaluate(b0,call)=(o0,z0) ->Yah o0 ->0<=clock z0 ->Q call ->Q z0).
{ intros q f xs x b0 ls0 rt0 o0 z0 Leaf Atq Hq En0 call Ev0 Fl0 _ Live.
apply bool_decide_spec in Leaf;subst f.
pose proof(YbI _ e1 q x _ xs b0 ls0 rt0 Atq Hq En0)as In0.
pose proof(reached_trans _ _ _ _ _ _ AtT In0)as Full.
pose proof(path_mapped _ _ _ _ Men Full)as Mc.
pose proof(entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Me1 Atq))En0)as Id;change(b0=Yh guestFn_get_code)in Id;subst b0.
exact(Yhih head call z0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o0 Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord(SkAll _ _ Full)Ev0 Fl0 Live). }
assert(Plan:Yea validate_tail e1 Q validate_tail).
{ apply(Y1B validate_tail e1 Q Yl5(Yeo9 YhhJ 7)validate_tail Me1 Same).
- intros p Pure s o1 z1 Atp Live Ev1 Flow1;destruct(evaluate_invariants _ _ _ _ Ev1)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Me1 Atp)as Ms.
exact(Same s z1 Ms(YdA no_reads YhD p Pure s z1 o1(proj1 Ms)Ev1)Dm Bm Live).
- intros site f args Good Here x body ls1 rt1 o1 z1 Atx Live En1 Ev1 Flow1.
exact(YeoA validate_tail e1 Q 0 YhhJ Me1 Same LeavesC 7 _ _ _ _ _ _ _ _ _ Good Atx Here En1 Ev1 Flow1(N.le_0_l _) (Same x(set_locals ls1(dec_clock x))(path_mapped _ _ _ _ Me1 Atx)eq_refl eq_refl eq_refl Live)).
- exact validate_tail_checked. }
exact(Plan e1 o z(reached_root _ _)Qe1 Z Flow).
- intros ex u Ev;exact(Callee _ _ Ev eq_refl).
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
Import QaU Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QaW QJ QG QQ QN QT Qac QaI Qfp Qah Qai ProtectedGlobal.
Import Qhl Qan Qay QSD Qak QWs QbS Qao Qxe Qlf Qbm QGV QFK QSM.
Import alignment.
Import Qay QaW Qai.
Import words.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qa8 Qak Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qac Qak Qaj QgU Qan Qel QbX Qab Qay Qau Qfq.
Import Qbs QbS QaC Qa7 Qct QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf Qad QQ QJ QaU Q6q QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau Qp6 QiQ QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qak Qac.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qvo Qo0 Qu8 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Quj Qbb QcT SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QaW QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU Qel QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QMK QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel QGO LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 QcT SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN QcT Qom.
Import Qan QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan QcT Qc4 QaN Qak QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ Qad QY Qab QQ QG QN QT QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import Q7a QbJJ QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qay Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg Qp6.
Import QN QT QJ QY Qad Qac SiteTracker Qak.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq QcT Qc4 Q7q QG Qan Qah Qdu QpX Qaj QaU Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import Qa8 QSM QGV Qay Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF Q5a.
Import QqW QcT QeN SiteTracker.
Import QpX QbJf Qp6 QZA QaC QaT QbS Qel Qau Qa7 Qlf Q7X QaN QfC Qct Q7q QbJJ QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK Qdj QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI Qac Qah QWs Qb0l Qak Qbm Qhl QaU QJ QaP QN Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QG Qke QcK QaW QY Qad Q7a.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG QT QN Qfx QaI QJ QY Qa5 QaR Qab Qak.
Import Qao Qac FrameIterationWork Qaj.
Import Qbr QaX Qcw Qeg Qai.
Import QZ6 Qah QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 Quj Qbm QfC QaN QqB.
Import Qvo QeN.
Import ProtectedGlobal QiQ.
Import QmF Qak QbJ Qom QaU.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ Qaj QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr QY Qay Qat Qab Qac QaP Qp8 Qbb Qct Qb2u.
Import Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 Qel QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb Qao Qar Qa6 QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QUR.
Import Qlf QiQ Qp6.
Import QDw.
Import QRx QvN.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import Qbm QjS QAk Qkh QaW QaX QbX Qfq Qa7 Qct Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 QbY QSX.
Import QbO Qbr QaC QaT Qau Qar QbS Qay Qha QUg Q5a Qel Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import Q7q SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK QT Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq QJ QY QN QaU QG Qak Qad QbKQ.
Import Qao Q7y QaC QbS Qat QaT Qar.
Import Qhl.
Import Qdu Qab Qbm QaU QQ QG Qac Qbs QcF QaQ QN QT ProtectedGlobal QcK.
Import Qad QrT QDC QDB QJ QY Qak QcDH QcDI Q7a QiQ Qaj Qlf QaW Qp6.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDJ QbIW QcDH Qak Qp6 QcDX Qv4 Q7z QcDt QcDn QcDu QcEH.
Open Scope N_scope.
  Theorem Yhir input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YD5 s ->reached QG.entry_call start YeB st ->reached YeB st YD5 s ->reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth YD5 s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached YD5 s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->forall o,evaluate(YD5,s)=(o,t) ->YaZ o ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t.
Proof.
intros D start Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o Run Flow Time watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Rx:YZ x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhi0 _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
pose proof(@warm_safe HostMemory.HostMemory)as Safe.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yk6,One)))by(vm_compute;reflexivity).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
pose proof Run as Run0.
destruct selection_ast as(A&B&C&Dd&E&G).
rewrite A in Run;destruct(Yhhf _ _ _ _ _ Run Flow)as[(_& ->)|(w1&_&_&Edge1&Next)];[exact Js|].
rewrite B in Next;destruct(Yhhf _ _ _ _ _ Next Flow)as[(_& ->)|(w2&_&_&Edge2&Capture)];[exact Js|].
assert(Path:lreach YD5 s YmD s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
pose proof(Yaa _ _ _ _ Path)as R0.
rewrite C in Capture.
refine(YhhI J SameJ YD5 s(strlit "rec")One(strlit "recover_authority")[Ytm]YfkL s t o Ms ltac:(rewrite<-C;exact R0)_ Capture Flow).
intros b ls rt Enr.
pose proof Enr as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
pose proof(YbI _ s YmD s _ _ Yk6 ls rt R0 ltac:(rewrite C;split;reflexivity)Enr)as Rrec.
pose proof(path_mapped _ _ _ _ Ms Rrec)as Mrec.
assert(RecJ:forall o0 u,evaluate(Yk6,set_locals ls(dec_clock s))=(o0,u) ->Yah o0 ->J u).
{ intros o0 u Ev Fin0.
exact(Yhi9 input ctxt s0 k head s u child[Ytm]Yk6 ls rt o0 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel Rrec)(reached_trans _ _ _ _ _ _ Rtl Rrec)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Enr Ev Fin0 Fr Own Pre BsA ArrF BsW Ord(SameJ s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Js)). }
split.
2:{ intros ex u Ev;exact(RecJ _ u Ev eq_refl). }
intros v u z o1 Ev Rt Et Fl1.
pose proof(YI _ _ _ _ Ev Mrec)as Mu.
set(mid:=set_var(strlit "rec")v(set_locals(locals s)u))in*.
assert(Mmid:mapped mid)by exact Mu.
pose proof(SameJ u mid Mu eq_refl eq_refl eq_refl(RecJ _ u Ev Logic.I))as Jmid.
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some v)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Dd in Et;destruct(Yhhf _ _ _ _ _ Et Fl1)as[(_& ->)|(w3&V3&Nz3&Edge3&Sq)];[exact Jmid|].
assert(NzV:v<>ValWord(n2w 0)).
{ intros ->.
assert(V0:eval mid(YfkI YfkL)=Some(ValWord(n2w 0)))by(rewrite rec_guard;cbn[eval lookup_kvar];rewrite Rec;vm_compute;reflexivity).
rewrite V0 in V3;injection V3 as Ew;exact(Nz3(eq_sym Ew)). }
pose proof(reached_child _ _ _ _ _ _ Rt ltac:(rewrite Dd;exact(Yur _ _ _ _ Edge3)))as R2.
destruct(YdHQ _ _ _ _ _ Sq)as[(r& -> &Wr)|(check&Warm&Ck)].
{ exfalso;destruct r as[| | | |rv|tag ex|ev];cbn[YaZ Yah]in Fl1;try contradiction.
- exact(QbIW.standalone_no_return mid z _ _ rv ltac:(unfold YRN in Wr;exact Wr)).
- subst tag;exact(Safe mid z ex(proj1 Mmid)Wr). }
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeJ kk(YRN,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhi8 input ctxt s0 k head s u zw child v bw lsw rtw(Some(panSem.Return vw))Yk6 ls rt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtl R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Ev NzV(EvAll _ _ Rt)Enw Bodyw Logic.I Js)as(key0&Ek&Jw&KRw&Words).
subst v.
set(Q:=fun x:state 64 HostMemory.HostMemory=>J x/\YZ x bs tx msg fence first(YkI owns key0)).
assert(Same:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 ->Q x0 ->Q y0).
{ intros x0 y0 Mx Eq Dm Bm;exact(@Yhi0 _(fun _ _=>False)head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcJ key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YA b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
rewrite E in Ck.
refine(YhhI J SameJ YD5 s(strlit "ok")One(strlit "validate_authorization_checks")[Ytm;Var Local(strlit "rec")]YfkM check z o1 Mc ltac:(rewrite<-E;exact R3)_ Ck Fl1).
intros fn ll shape Env.
destruct(Yds check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof(YbI _ s Y64 check _ _ _ ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
pose proof(reached_trans _ _ _ _ _ _ Rtl Rv)as RtV.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YD bs))).
{ intros p0 u0 Rr;pose proof(reached_trans _ _ _ _ _ _ RtV Rr)as Ru.
exact(YhhK input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
assert(ValJ:forall r y,evaluate(Yh guestFn_validate_authorization_checks,env)=(r,y) ->Yah r ->J y).
{ intros r y RunV Fin.
pose proof(YaP _ _ _ _ Rv)as Clock;pose proof RunV as RunV1;unfold env in RunV1,Clock;rewrite Run0,RunV1 in Clock;cbn[snd]in Clock.
exact(proj1(Yhiq input ctxt s0 k head env y depth after r child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV Fin ltac:(lia)Qv)). }
split.
2:{ intros ex y RunV;exact(ValJ _ y RunV eq_refl). }
intros vv y z2 o2 RunV Rt2 Et2 Fl2.
pose proof(ValJ _ y RunV Logic.I)as Jy.
pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
set(last:=set_var(strlit "ok")vv(set_locals(locals check)y))in*.
assert(Ml:mapped last)by exact My.
pose proof(SameJ y last My eq_refl eq_refl eq_refl Jy)as Jl.
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfkM ltac:(vm_compute;reflexivity)last z2 o2(proj1 Ml)Et2)as Df.
destruct(evaluate_invariants _ _ _ _ Et2)as(Dfm&_&Bfm&_).
exact(SameJ last z2 Ml Df Dfm Bfm Jl).
Qed.
End QcEI.
Module QcEJ.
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
Import Qcy Qcv Qau QbM Qar Qfq Qae QaT Qa7 QT QJ QZ QaP QaQ Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import QZ QT Qaa Qiq Qab Qar Qae QbA QaQ QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import QbA Qau QbM Qbs QcDc QT QJ QaT Qae Qab Qar Qaa QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qar Qa7 Qau QaT QbA QZ Qaa.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qha Qau Qar Qa7 QcF Qaa Qcv QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QJ QiQ QZ QgU QbX Qab Qau Qfq QbM Qa7 QbA Qae Qaa Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf.
Import QhS Qms Qhi Qgq Qj0 Qh8.
Import Qao Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QcDc QaQ Qab QT QJ Qp8 Qeg Qat Qhl Qar Qau Qcv Qae QZ Qa7 Qaa QaT QbA QaP Qcy Q7z QbM.
Open Scope N_scope.
  Theorem Yhis {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:YZ s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->w2n tx+72<=w2n hp ->Yc6 s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Yc6 t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi TxHp(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhhk off Hoff)as(spec&Member&Eoff).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Ya8 s h hq q row Rq(YaQ s hq row Ready)).
change(Yj s tx off=Word(Yq q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yj in*;rewrite Keep;[exact Slot| |right];destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydn s hq row b len Ready Seg)as(_&SpH).
unfold YU,YA in*.
apply Keep;lia.
Qed.
End QcEJ.
Module QcEK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat QfD Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QaW QJ QG QQ QN QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan Qay QSD QWs QbS Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qay QaW Qai.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QgU Qan Qel QbX Qab Qay Qau Qfq.
Import Qbs QbS QaC Qa7 Qct QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QQ QJ Q6q QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau Qp6 QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 Qu8 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb QcT SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QaW QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU Qel QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QMK QjZ QhC QLr QaB QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel QGO LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 QcT SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN QcT Qom.
Import Qan QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker QaB Qac.
Import Qab QaC QbS QaQ Qa8 QEc QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan QcT Qc4 QaN QaB QaZ QiG Qlf Q5a Qat QaT Qawf.
Import Qfi Qb4A QgI Qdr Qac Q7V Qb4j Qau Qa7 Qar QJ Qad QY Qab QQ QG QN QT QU QaP Qb4k.
Import QaQ QaC QbS Qct Qb4l QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import Q7a QbJJ QZA QTP.
Import Qdj QWs Qfi QjA QfD QcK Qb0l Qb3g QjQ QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qay Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg Qp6.
Import QN QT QJ QY Qad Qac SiteTracker QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp QcT Qc4 Q7q QG Qan Qah Qdu QpX Qaj QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qb7S.
Import Qa8 QSM QGV Qay Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF Q5a.
Import QqW QcT QeN SiteTracker.
Import QpX QbJf QW7 Qsy Qp6 QZA QTP QaC QaT QbS Qel Qau Qa7 Qlf Q7X QaN QfC Qct Q7q QbJJ QyQ QaB.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK Qdj QFK Qxe QaMp QQ Qdu QaQ QjA QfD Qar Qfi QgI Qac Qah QWs Qb0l Qhl QJ QaP QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QG Qke QcK QaW QY Qad Q7a.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG QT QN Qfx QaI QJ QY Qa5 QaR Qab QU.
Import Qao Qac FrameIterationWork QaB Qaj.
Import Qbr QaX Qcw Qeg Qai.
Import QZ6 Qah QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 QfC QaN QqB.
Import QeN.
Import ProtectedGlobal QiQ.
Import QmF QbJ Qom.
Import QjA QfD QgI Qa6 QaZ Qgv.
Import QXi QTP QGV QSM Qlf QaQ QaB Qaj QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a QjQ Qao.
Import Qdr QY Qay Qat Qab QU Qac QaP Qp8 Qbb Qct Q47 Qb2u.
Import QQm Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 Qel QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah.
Import ProtectedGlobal.
Import QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb QU Qao Qar Qa6 QaB QN QT Qnr QaZ QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QUR.
Import Qlf QiQ Qp6.
Import QDw.
Import QRx QvN.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF QjQ.
Import Qfp QhC Qjd Qjt Qaqt.
Import QjS QAk Qkh QaW QaX QbX Qfq Qa7 Qct Qa3 QnV QaZ QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QrT QlW Qao.
Import MessageFields QaB.
Import QGW.
Import Qab.
Import Qa6 QbY QSX.
Import QbO Qbr QaC QaT Qau Qar QbS Qay Qha QUg Q5a QcDC Qel Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import Q7q SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq QJ QY QN QG Qad QbKQ.
Import Qao Q7y QaC QbS Qat QaT Qar.
Import Qhl.
Import Qdu Qab QQ QG Qac Qbs QcF QaQ QU QN QT ProtectedGlobal QcK.
Import Qad QrT QDC QDB QJ QY QcDI Q7a QiQ Qaj QaB QaZ Qsy Qlf QaW Qp6 Qv4 Q7z QcDt QcDn QcEH.
Open Scope N_scope.
  Lemma Yhit {F} key sh f args q(s t:state 64 F)body ls rt val u:evaluate(DecCall key sh f args q,s)=(None,t) ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->QJ.child_run(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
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
Theorem Yhiu {ExtraR:word 64->N->Prop} input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib key0:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YD5 s ->reached QG.entry_call start YeB st ->reached YeB st YD5 s ->reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth YD5 s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached YD5 s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->Ya s(strlit "authority")(n2w 0) ->evaluate(YD5,s)=(None,t) ->lower<=clock t ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(YkI owns key0) /\ w2n key0+20<=dimword 64/\(forall a,YcJ key0 20 a ->YA key0 24 a).
Proof.
intros D start Rsel Visit Rtail AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Run Time Chosen Nz watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>J u/\YZ u bs tx msg fence first(YkI owns key0)).
assert(Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(@Yhi0 _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(YfkN _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(YfkN _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YD5 s YmD s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YHV _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhl _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yk6,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Ytm]Yk6 ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite Yeiq in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(YfkN _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YMR _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeJ kk(YRN,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YHV _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhl _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite Yeiq in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YfkN _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3s _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
  pose proof(Yaa _ _ _ _ Path)as R0.
pose proof(reached_child _ _ _ _ _ _ R0(Yhit _ _ _ _ _ s _ Yk6 ls One _ z Capture0 Enr Recover))as R1.
pose proof(reached_child _ _ _ _ _ _ R1 ltac:(rewrite Dd;exact(Yur _ _ _ _ Edge3)))as R2.
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
assert(Env:QJ.entry_call check(strlit "validate_authorization_checks")[Ytm;Var Local(strlit "rec")]fn ll shape)by(exists vv;auto).
pose proof(YbI _ s Y64 check _ _ fn ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
  destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhi8 input ctxt s0 k head s z zw child(ValWord key0)bw lsw rtw(Some(panSem.Return vw))Yk6 ls One written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtail R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Recover ltac:(intros Ez;injection Ez as Ez;exact(Nz Ez)) (EvAll _ _ R1)Enw Bodyw I Js)as(key&Ek&Jw&KRw&Words).
injection Ek as<-.
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
  pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Look2 as L2.
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(Yds check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcJ key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YA b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
pose proof(reached_trans _ _ _ _ _ _ Rtail Rv)as RtV.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtail))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YD bs))).
{ intros p0 u0 R;pose proof(reached_trans _ _ _ _ _ _ RtV R)as Ru.
exact(YhhK input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
pose proof(YaP _ _ _ _ Rv)as Clock;rewrite Run0,RunV in Clock;cbn[snd]in Clock.
destruct(Yhiq input ctxt s0 k head env y depth after(Some(panSem.Return ok))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV I ltac:(lia)Qv)as(Jy&KRy).
  pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
pose proof(Same y last My eq_refl eq_refl eq_refl(conj Jy KRy))as Ql.
assert(Ml:mapped last)by exact My.
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(Same last fin Ml Df Dfm Bfm Ql)as Qf.
pose proof(YI _ _ _ _ Assign0 Ml)as Mf.
pose proof(Same fin(YcU check fin(strlit "ok"))Mf eq_refl eq_refl eq_refl Qf)as Qe.
destruct(Same(YcU check fin(strlit "ok"))(YcU s(YcU check fin(strlit "ok"))(strlit "rec"))Mf eq_refl eq_refl eq_refl Qe)as(Jt&KRt).
exact(conj Jt(conj KRt(conj Fit Words))).
Qed.
End QcEK.
Module QcEL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat QfD Qfx Qbs Qae Qaa QaN Qab QJ QG QQ QT QaI Qfp ProtectedGlobal.
Import Qhl QaG QSD QPk Qvy QWs Qao Qxe Qlf QGV QFK Qbz QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qa7 Qao.
Import panSem.
Import QGV Qau Qa7 Qlf Qae QQ QJ Q6q QT.
Import extra.
Import QT QQ Qab QJ Qau QiQ Qae Qaa Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT Qbz QaP Qao.
Import Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg Qbz.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker.
Import Qab QaQ QEc QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT Qawf.
Import Qfi Qb4A QgI Qdr Q7V Qb4j Qau Qa7 Qae QJ Qab QQ QG QT QaP Qb4k.
Import QaQ Qb4l QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA QTP.
Import QaG QWs Qfi QjA QfD QcK Qb0l Qb3g QjQ QaN.
Import ProtectedGlobal.
Import QPk Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qa7 QbJB Qab Qvy QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker Qae Qaa.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qdu QpX QbJp QDB Qbz.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qb7S Qke QSM QGV Qc4 Qat.
Import Qkj QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA QTP Qau QaT Qa7 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI QG.
Import Qbz QhK QFK Qxe QaMp QPk QQ Qdu QaQ QjA QfD Qfi QgI Qae Qaa QWs Qvy QcK Qb0l Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao.
Import Qv4 Q7z QcDn QcDm.
Open Scope N_scope.
  Theorem Yhiv {F}{ExtraR:word 64->N->Prop}(head x t:state 64 F)(child:word 64)f args body ls rt r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped x ->YE x child ->YH child ->owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->owns(n2w 88)(w2n bs+80-88) ->YpT f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J(set_locals ls(dec_clock x)) ->YZ(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Active Fr Own Order Pre Fee Enter Run watch J Js KR.
pose proof Js as((_&Gr&_&_) &_).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&L1&L2&L3&L4&L5&_).
pose proof(Yenf x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Away;exact(YhB body(set_locals ls(dec_clock x))a(proj1 M)(YTd x _ _ _ _ _ child a(proj1 M)Active Away Fee Enter) (_,_)(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a<w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite !Yo in Eq by(destruct Jj as[->|[->| ->]];try destruct I as[<-|[<-|[<-|[<-|[]]]]];change(dimword 64)with 18446744073709551616;lia).
destruct Jj as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[]]]]];lia. }
refine(Yhhz head(set_locals ls(dec_clock x))t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Order _ _ D B Cw KR Js).
- intros h H;pose proof(YvO _ h hp H Ptr)as E;subst h.
exists hp;split;[exact Top|split;[exact A|split;[lia|split;[exact Cap|exact Low]]]].
- intros key InK;exact(G key(or_intror InK)).
Qed.
End QcEL.
Module QcEM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QQ QJ QT QcK Qxe.
Import SourceSemantics Parameters.
Import QGV Qfi QgI Qlf Qae Qad.
Import QpX SiteTracker QSM.
Import Q5a QcCw Qbb Qat Qao.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfq Qae QaT Qa7 QQ QT QJ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT Qiq QQ Qab Qae Qad QaQ QkZ QBq Qfi QgI.
Import QGV SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import QSM QaT QVq.
Import extra.
Import ffi.
Import QT QJ Qom.
Import panSem.
Import QGV Qau Qa7 Qlf Qad Qae QQ QJ Q6q QT.
Import lemmas.
Import Qae Qad QQ Qab Qau QiQ.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qae Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import QwZ Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Qc4 QiG.
Import QkZ.
Import QZA.
Import QjA Qgv.
Import QXi.
Import QGV QSM.
Import QhS Qeg Qms Qgq Qj0 Qh8.
Import Q5a.
Import Qa3 QnV.
Import ProtectedGlobal.
Import QK1 QIs Qha Qhl Q6q QcDN Qa6 QlW Qhi.
Import Qars.
Import QatT Qdr QBq Qau QaT Qa7 QaQ QT QJ QQ Qab Qb0l QaP Qad Qae Qlf Q7X QaN Qxe Qbb QqB Qao.
Import SiteTracker.
Import Qfi QgI QbMy QVq Qv4 Q7z QcDd.
Open Scope N_scope.
  Theorem Yhiw {F}{ExtraR:word 64->N->Prop}(hw s mid:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(hp:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->Yn s hp ->Yn mid(Yac hp(n2w 24)) ->w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy ->YdS s mid(w2n hp)23 ->(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) ->registered_scan_tables mid bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG mid msg ->memaddrs mid=memaddrs s ->be mid=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J mid/\YZ mid bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord Fr H Top Size Cells Names Live D Bm watch Outside J(((Layout& (Sc&Ix) &Pair&Words) &Ps&StS&RdS) &KR).
pose proof(Yu7 s written second hp Pair H)as Floor.
assert(Al:aligned 3(Yac hp(n2w 24))=true)by exact(Yl7 _ _).
split.
2:{ destruct(YAc s bs tx msg fence first hp _ KR H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 mid(Yac hp(n2w 24))Top Al ltac:(lia)(Names(strlit "bs")ltac:(discriminate))(Names(strlit "ts")ltac:(discriminate))D Bm).
intros a C;destruct(YYr s bs tx msg fence first hp _ old fresh warm KR(or_introl Pre)H G a C)as(_&Hi).
exact(Cells a(or_introl Hi)). }
split;[split;[|split;[exact Live|split]]|].
- refine(YQ5 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s mid hp _ _ Layout Ix Ms H Top Al ltac:(lia)_ D Bm _).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvn s mid written second hp _ Pair H Top Al ltac:(lia)D Bm);[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<-(Words a W);apply Cells;destruct(Outside a W);[left|right];lia.
- pose proof(proj1 Sc)as(hS&_&_&_&HS&_&_&L1S&L2S&L3S&L4S&L5S&_).
pose proof(eq_trans(eq_sym HS)H)as EhS;injection EhS as EhS;subst hS.
split;[|split;[apply(YEh s mid tx fence StS D(Names(strlit "ts")ltac:(discriminate)));intros cS LoS HiS;apply Cells;left;lia|apply(YGi s mid tx hp _ RdS H Top ltac:(lia)D Bm ltac:(lia));intros ax Ha;apply Cells;left;exact Ha]].
apply(Yhgo s mid _ _ _ _ _ _ _ _ _ _ _ _ _ hp(Yac hp(n2w 24))Ps);[|exact H|exact Top|exact Al|lia|exact Fr].
split;[intros k I;apply Names;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate|split;[exact D|split;[exact Bm|split;[exists hp,(Yac hp(n2w 24));split;[exact H|split;[exact Top|lia]]|]]]].
intros c[Lo|Hi];apply Cells;[left;exact Lo|right;lia].
Qed.
End QcEM.
Module QcEN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY QT QaW Qbm QaU QcK Qbj Qxe.
Import SourceSemantics Parameters.
Import QGV QbJF Qfi QgI Qlf Qad Qbj.
Import QpX SiteTracker QSM.
Import Q5a QbJD Qbb Qat Qao QcCy.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfq QaT Qa7 QY QQ QT QJ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT Qiq QQ Qac Qab Qad QaQ QkZ QBq Qfi QgI.
Import QGV Qaq SiteTracker QaU QG ProtectedGlobal Qlf QJ Qa7 Qau.
Import QSM QaT.
Import extra.
Import ffi.
Import QT QY QJ Qom.
Import panSem.
Import QGV Qau Qa7 Qlf Qad QQ QJ QaU Q6q QT.
Import lemmas.
Import Qad QQ Qaj Qab Qau QiQ QaW.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import QaT QG Qac Qaj QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qbj Qac.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QaW QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qdc Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import QEc.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb17 Qb16 Qb1L Qc4 QiG Qawf.
Import Qb4A Q7V Qb4j Qb4k.
Import Qb4l QkZ.
Import QZA.
Import QjA QfD Qgv.
Import QXi.
Import QTP QGV QSM.
Import QhS Qeg Qms Qgq Qj0 Qh8.
Import Q5a QjQ.
Import Qa3 QnV.
Import ProtectedGlobal.
Import QK1 QIs Qha Qhl Q6q QcDN Qa6 QlW Qhi.
Import Qars.
Import QatT QuH Qaj Qdr QBq Qau QaT Qa7 QaQ Qbm QaU Qb0l QaP Q7X Qxe Qbj Qbb QqB Qao.
Import Qfi QgI.
Import QqW QeN SiteTracker QJ.
Import QaN Qaq QpX Qlf QT QQ Qac Qab QG Qke QcK QY Qad QcCy QbJf QbJF QbJD QaW QcDV Qv4 Q7z QcEM QcDn.
Open Scope N_scope.
  Theorem Yhix {F}{ExtraR:word 64->N->Prop}(head start hs:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)lower:mapped start ->reached QG.entry_call start Yi2 hs ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in let Q:=fun u0:state 64 F=>J u0/\YZ u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall q f xs u b ls rt o t,YKi f=true ->lreach Yi2 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t) ->forall q s o t,Ybon q=true ->lreach Yi2 hs q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Q s ->Q t.
Proof.
intros M Rv Pre Ord Fr Own watch Outside J Q Writer q s o t Mark Lex Run Good Cut Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhi0 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(Yfir start s q(proj1 M)(reached_trans _ _ _ _ _ _ Rv Visit)Mark)as ->.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rv Visit))as Ms.
pose proof Qs as(((_&Scan&_&_) &_) &_).
destruct(Yfim s t o bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Ms Scan Own Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
pose proof(reached_byte_order _ _ _ _ PubReached)as Bm.
pose proof(Yhiw head s mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp Ms Pre Ord Fr H Top Size Cells Names Live D Bm Outside Qs)as Qm.
assert(At:lreach Yi2 hs YVF mid)by exact(Yqu _ _ _ _ _ _ Lex Site).
assert(Qf:Q fin).
{ refine(YET YVF mid Q(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))Mm Same0 _ _ publish_code_set_code_only o fin Qm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
apply bool_decide_spec in Write;subst f.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Yqu _ _ _ _ _ _ Site V)as Inner.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Inner)Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite Run,Body in Later;cbn[snd]in Later.
exact(Writer p(strlit "set_code")args x body loc sh z final set_code_writer_nowarm Caller Here En Body Out ltac:(lia) (Same0 x(set_locals loc(dec_clock x))(path_mapped _ _ _ _ Mm(Yaa _ _ _ _ V))eq_refl eq_refl eq_refl P)). }
exact(Same0 fin t(YI _ _ _ _ Pub Mm)(f_equal(fun z=>(memory z,globals z))End)(f_equal memaddrs End)(f_equal be End)Qf).
Qed.
End QcEN.
Module QcEO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QJ QG QQ QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan Qay QSD QWs QbS Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qay Qai.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QgU Qan QbX Qab Qay Qau Qfq.
Import Qbs QbS QaC Qa7 Qct Qaq QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QQ QJ QaU Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau Qp6 QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qex Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QU Qad QbJ Qkz QeN Qex Qom.
Import Qan QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ Qad QY Qab QQ QG QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qay Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg Qp6.
Import QT QJ Qaq QY Qad Qac SiteTracker Qch QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qex Qc4 QG Qan Qah Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM QGV Qay Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QqW QeN Qex QpX QbJf Qlf Qct QcK Qp6 QZA QaC Qar QaQ Qau QaT Qa7 QbS Qch QGf Q6q.
Import SiteTracker.
Import Qagm.
Import Qbb.
Import Qf1 Qva.
Import QbKO QiY Qfx.
Import QaCl QbJ Qc4 Qa8.
Import Qan QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qaj Qab QaI.
Import Qac Qdu Qao Qdj QFK Qxe.
Import Qhl QgU QaN QhK QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq Qaq QJ QY QaU QG Qad QbKQ.
Import Qom.
Import Qgv.
Import QXi Qha QGV QSM Qlf QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 Qct Qa7 Qau Q5a.
Import Q7y QbS Qat QaT.
Import QjA Qar Qfi QgI Qah QWs Qb0l.
Import Qhl QcF QaQ QcDF Qxe QpX QG Qke QcK QbJf.
Import QT QU Qao Qer QaI FrameIterationWork QJ Qab.
Import QaC Qbs QQ ProtectedGlobal QY.
Import Qaq Qac.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu QcDE.
Import list rich_list.
Import Qj6 QDC Qex QcDF QcDE Qp6 Qaj QbJ Qdr QY Qay Qat Qab QU Qac QaP Qp8 Qbb Qct Qb2u.
Import Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qar QT Qa8 QcR QJ QG.
Import Ast HostMemory.
Import Qa3 QnV QY Qah.
Import QK1 QIs Qaq QbS Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 Qan QcR.
Import Qbs.
Import QG QaN QbO.
Import ProtectedGlobal Qdj QaI Qaj.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb QU Qao Qar Qa6 QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QaC QUR.
Import QhC Qlf QiQ Qp6 Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr Qai.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 Qay QgA QmF QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QG QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU QY Qa5 Qab.
Import QaU Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU Qao QQ Qa6 Qgi QtQ Qbb Qa3 Q8W Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx.
Import Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Q8W Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu Qdj QjS QAk Qkh Qc4.
Import ProtectedGlobal Qa8.
Import Qaj QaX Qac QgU QbX Qfq Qa7 Qct QcR Qa3 QnV QK1.
Import Qaq QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QY QO7 QCE.
Import QU QjF QbJ QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qah QG Qa6 Qan Qai QT QaN QbY QQ QSX QJ.
Import QbO Qbr Qad QaC QaT Qau Qar QbS Qay Qha QUg Qbb Q5a QaU Q6q QcDI QcDS Qv4 Q7z QcE9 QcEG.
Open Scope N_scope.
  Theorem Yhiy {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth Yi2 hs ->reached YeB st Yi2 hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in forall q f xs u b ls rt o t,(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->lreach Yi2 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\YZ call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord watch J q f xs u b ls rt o t Which Path Here Enter call Ev Fin Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Yjk _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Yf0 f _ _ _ _ xs Path Here)as InA.
pose proof(YbI _ hs q u f xs b ls rt Ru Here Enter)as Inside.
destruct valid_body_getter_args as(A1&A2);destruct getter_lookups as(L1&L2).
destruct Which as[->| ->].
- rewrite A1 in InA;destruct InA as[<-|[]].
destruct(Yds u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(Yhio(Yh guestFn_account_exists)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_intror eq_refl)))account_exists_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
- rewrite A2 in InA;destruct InA as[<-|[]].
destruct(Yds u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(Yhio(Yh guestFn_get_pre_state_account)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_introl eq_refl)))getter_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
Qed.
Theorem Yhiz {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->reached YeB st Yi2 hs -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in forall q xs u b ls rt o t,lreach Yi2 hs q u ->YN q(strlit "get_code")xs ->QJ.entry_call u(strlit "get_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->J call/\YZ call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord watch J q xs u b ls rt o t Path Here Enter call Ev Fin Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbI _ hs q u _ xs b ls rt(Yaa _ _ _ _ Path)Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Rsth Inside)as Rt.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Visit Rt))as Mc.
pose proof(Qch.entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit Rsth)(Yaa _ _ _ _ Path))))Enter)as Id;change(b=Yh guestFn_get_code)in Id;subst b.
pose proof(YhhK input ctxt s0 k st _ call bs D Visit Rt(KeysB _ _ Rt))as Buf.
exact(Yhih head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord Buf Ev Fin Live).
Qed.
End QcEO.
Module QcEP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QaW QJ QG QT QaI Qfp QU Qai ProtectedGlobal.
Import Qhl Qan QSD QWs QbS Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import QaW Qai.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QY QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU Qaj QgU Qan QbX Qab Qau Qfq.
Import Qbs QbS QaC Qa7 Qct QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QJ Q6q QT.
Import extra.
Import QT Qad Qaj Qab QJ Qau QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qad QY.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QaW QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaC QbS QaQ Qa8.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qau Qa7 Qar QJ Qad QY Qab QG QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ QY Qad SiteTracker QU.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 QG Qan Qdu QpX Qaj QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM QGV Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QqW QeN QpX Qlf Qct QcK QZA QaC Qar QaQ Qau QaT Qa7 QbS QGf Q6q.
Import SiteTracker.
Import Qagm.
Import Qbb.
Import Qf1 Qva.
Import QbKO QiY Qfx.
Import QaCl QbJ Qc4 Qa8.
Import Qan QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qaj Qab QaI.
Import Qdu Qao Qdj QFK Qxe.
Import Qhl QgU QaN QhK QT QU Qke QaMp QaP QWs QcR Qai Qaqz Qgq QJ QY QG Qad QbKQ.
Import Qom.
Import Qa6 Qbb Qgv.
Import QXi Qha QGV QSM Qlf QhS Qeg Qms Qai Qhi Qj0 Qh8 Qct Qa7 Qau Q5a.
Import Q7y QaC QbS Qat QaT QaP.
Import QjA Qar Qfi QgI QWs Qb0l.
Import Qao.
Import Qhl.
Import Qdu Qaj Qab QY QG Qbs QcF QaQ QU QT Qad ProtectedGlobal QcK.
Import QJ Qgq QcDG QaW QcDF Qv4 Q7z QcEG.
Open Scope N_scope.
  Theorem Yhj0 {ExtraR:word 64->N->Prop}(R0:prog 64)input ctxt s0 k(head e0 fin0 en t depth after:state 64 HostMemory.HostMemory)r0(v:panSem.v 64)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth R0 e0 ->reached YeB st R0 e0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(R0,e0)=(r0,fin0) ->lower<=clock fin0 ->reached R0 e0(Yh guestFn_get_account)en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J en/\YZ en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run0 Cut At Ev watch J Pen.
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run0,Ev in Clock;cbn[snd]in Clock.
exact(Yhio(Yh guestFn_get_account)input ctxt s0 k head en t depth after(Some(panSem.Return v))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(YhhF _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(reached_trans _ _ _ _ _ _ Rst0 At)U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev I ltac:(lia)Pen).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 QdC Qa7 QbA QbS QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf QDj Qat Qaa Qa0 QbA QaT QbW.
Import Q57 Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW QqV.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ QBq.
Import Qdr Qa0.
Import QOa SiteTracker.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QcD8 QbLJ QbLN QdC Qcv Qk3 QTP QcQ Qcy QbW Qfi Qat QbA QpU QgI QYd QrW Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha QaT QbS.
Import QbKX QqV QGV QSM Qlf QaQ QT QU QQ Qad QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab Qh8 Qct QZ Qa7 QaL Qau QaP Qbi QaC QjH Qar Q70 QjQ Qao Qaa.
Import QcDg QcE1 QcDj QcD7 Q57.
Open Scope N_scope.
  Theorem Yhj1 {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) /\ (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Strong Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhh2 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Strong Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &_&RCt&FrK).
destruct(YpM s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(Yhhr t top0 top Ht0 Ht)as E0;subst top0.
pose proof(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(YfnI s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(YdZ s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhhr s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhhr s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(Yhhr t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yj in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya8 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|split;[intros h1 h2 Hs1 Ht2;pose proof(Yhhr s h1 hp Hs1 H)as Ea;pose proof(Yhhr t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1|exists top,mv;exact(conj Ht(conj Am Rm))]].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhhr s h hp Hh2 H)as Eh;subst h.
destruct(YhiI s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEQ.
Module QcER.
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
Import Qcy Qcv Qau QbM Qa0 Qfq Qae QaT Qa7 QU QQ QT QJ QZ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qiq QQ Qab Qae Qa0 QaQ QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QcDN.
Import panSem.
Import Qa0 Qau QbM Qbs QcDc QT QJ QQ QaT Qae Qab QU QZ Qh8 Qhl.
Import lemmas.
Import Parameters.
Import Qa0 Qa7 Qau QaT QZ.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qha Qau Qa7 QcF Qcv QaT.
Import extra.
Import ffi.
Import Qom Qlf Q6q QT QQ QJ QiQ QZ QU QgU QbX Qab Qau Qfq QbM Qa0 Qa7 Qae Qao Qcv.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qa0 QaT Qau QK5 QaN QaX QgU QbX QbM Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG.
Import QkZ.
Import Qdr.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QSM Qlf.
Import QhS Qms Qhi Qgq Qj0 Qh8.
Import Qao Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QqV QWu QcDc QaQ QQ Qab QT QJ Qp8 Qeg Qat Qhl Qau Qa0 Qcv Qae QZ Qa7 QaT QU QaP Qcy Qb3V Q7z Q57 QbM.
Open Scope N_scope.
  Lemma Yhj2 {F}(u:state 64 F)tx spec dst:Yc6 u tx ->(record_offset spec=16 \/record_offset spec=48) ->Yj u tx(record_offset spec)=Word dst ->YemM u spec dst.
Proof.
intros(hq&Hq&Rd)Off Sl;right.
intros hp row H Ad Rr.
destruct(Rd _ Off)as(r0&S0&R0).
rewrite Sl in S0;injection S0 as Ed.
pose proof(QWu.YmC _ hp hq H Hq)as E;subst hq.
pose proof(Ya8 u hp hp row r0 Rr(YaQ u hp r0 R0)ltac:(congruence))as E;subst row.
exact R0.
Qed.
  Theorem Yhj3 {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:YZ s bs tx msg fence first owns ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yc6 s tx ->(forall off,off=16 \/off=48 ->Yj t tx off=Yj s tx off) -> (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row) ->Yc6 t tx.
Proof.
intros RT Tin O1648 Slot M T Kk V Run(hq&Hq&Rd)SlotK(top&mv&Ht&Am&Rm).
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QWu.YmC _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YpM _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top2&Ht2&At2&Span)).
pose proof(QWu.YmC _ top2 top Ht2 Ht)as E1;subst top2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(N.eq_dec off(record_offset spec))as[Eo|Ne].
- exists mv;split;[|exact Rm].
rewrite(SlotK off Hoff),Eo,Slot,Am;reflexivity.
- destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhhk off Hoff)as(peer&Pin&Eoff).
destruct(List.In_nth_error tx_rows peer Pin)as(j&Nj).
assert(Neq:spec<>peer)by(intros E;subst peer;exact(Ne(eq_sym Eoff))).
assert(Sp:Yj s tx(record_offset peer)=Word(Yq kept))by(rewrite Eoff;exact Sk).
exists kept;split.
+rewrite(SlotK off Hoff);exact Sk.
+apply(YclD t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YemR s t bs tx msg fence first owns false spec dst key value ret peer j kept h1 RT Tin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcER.
Module QcES.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ QZ QU Qaa Qfj.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 Qa7 QbS Qbv QaC Qae Qaa Qar Qao Qb1 QhX.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qb1 Qbv Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf QhX Q5a Qfj Qat Qaa Qa0 QaT.
Import Qfi QgI Qdr Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import QbS.
Import Qfi Qdr QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import QZA.
Import QjA QgI Qa6 QaZ Qbb Qgv.
Import QXi Qha QGV QSM Qlf QaQ QT QU QQ Qad QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab Qh8 QZ Qau QaP QaC Qa7 Qct Qar Q5a Qfj Qb1 Qbv QhX Q70 QjQ Qao Qaa.
Import Parameters.
Import Qv4 Qb4G Q7z QcE2 QcDm QcE4 QcEQ QcER.
Open Scope N_scope.
  Theorem Yhj4 {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin O1648 Slot Fit QK T Kk V Run watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(destruct O1648 as[E|E];rewrite E;intros I;cbn in I;destruct I as[E2|[E2|[E2|[E2|[]]]]];discriminate E2).
assert(Off64:record_offset spec<=64)by(destruct O1648 as[E|E];rewrite E;lia).
pose proof(Yhj2 s tx spec dst RdS O1648 Slot)as Strong.
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(YZ s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvO s x y Hx Hy);lia).
pose proof(YhiO s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrg s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(YdZ s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcJ key(record_key_size spec)x ->exists b len,(Kx b len \/mtrR b len) /\YA b len x).
{ intros x W0;destruct(QK x W0)as(b&len&Kb&C);exists b,len;split;[left;exact Kb|exact C]. }
destruct(Yhj1 s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/mtrR b len)spec dst key value ret M Lay Ix KR3 Sub Tin Mut Off64 Strong Slot Fit QK2 T Kk V Run)as(Lt& (Sct&Ixt) &RTt&Frm&High&WarmK&Mono&Exp).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof(w2n_lt h1)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite HLm,Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YA;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(YhiN t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[refine(Yep0 s t bs tx msg fence first owns false spec dst key value ret RTs Tin _ Slot M T Kk V Run StS _)|refine(Yhj3 s t bs tx msg fence first owns spec dst key value ret RTs Tin O1648 Slot M T Kk V Run RdS _ Exp)]].
2:{ cbn;destruct O1648 as[E|E];rewrite E;discriminate. }
2:{ unfold Yj;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YA;rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yj;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YA;destruct Hoff as[-> | ->];rewrite Yo by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(YdZ t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(YhiO s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhiJ s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yj s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf5t s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yj in*;rewrite(Mw off Off);exact Sw.
- exact(YeM s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(YdZ t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
End QcES.
Module QcET.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdC Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq QbM Qa0 QdC Qa7 Qbh QaC QaL Qae Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qeo Qeh Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QbM QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi QaC Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qey Qat QbM Qa0 Qbh QaT Qbk QbW.
Import QgI Qeh Qdr Qau Qa7 Qbi Qar Qae QJ Qad Qab QQ QT QaP.
Import QaL QaC Qcy QRE QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import QMw.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QRE QgI Qeh QbKv Qcy QQm Qcv.
Import QbMw Qeo Qbb QaC Qbk Qbh QaL Qey Qbi QT QJ QQ Qae Qad Qab Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QSM QdC QbM QcDR QcDm.
Open Scope N_scope.
  Lemma Yhj5 {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb(sz:N):Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YhhZ X hp kb sz) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yftv X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(YnP t h0 dir parts records zones Dir b len P))).
Qed.
Lemma Yhj6 {F}(t:state 64 F)bs tx msg owns X hp kb(sz:N):YjX t bs tx msg owns(YhhZ X hp kb sz) ->YjX t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YA in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhj7 {F}(t:state 64 F)top X hp kb(sz:N):Y72 t top(YhhZ X hp kb sz) ->Y72 t top X.
Proof.
intros C ix N R b len S;apply(Yftv X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcF t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhj8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(sz:N)(owns X:word 64->N->Prop):mapped s ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbG s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->YjX s bs tx msg owns X ->Y72 s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbG t msg/\ YjX t bs tx msg owns X/\Y72 t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->w2n kb+sz<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YvO s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya8 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yue s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=YhhZ X hp kb sz).
assert(RCY:Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YvO s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(YnP s hp dir parts records zones Dir b len P))). }
assert(CovY:YjX s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YvO s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YA;lia. }
assert(IxY:Y72 s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcF s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YA b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YA in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfoF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yhj5 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb sz RCt)|split;[exact Ixt|split]].
- exact(Yhj6 t bs tx msg owns X hp kb sz Covt).
- exact(Yhj7 t top X hp kb sz IxCt).
Qed.
Theorem Yhj9 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64)(sz:N):YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbG s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 ->w2n kb+sz<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbG t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YvO s h hp H0 H)as E;subst h.
destruct(Yhj8 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb sz owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YxZ s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydn s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcET.
Module QcEU.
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
Import Qau Qbh Qa0 Qar Qfq Qae QaL QaC QaT Qa7 QQ QT QJ QZ QaP QbW Qbi QaQ QaE Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import QaC QZ QT Qaa QaE Qiq QQ Qab QaL Qar Qae Qad Qbi Qbh Qbk Qa0 QaQ QkZ QBq Qfi QVq Qey Qk3 QgI.
Import QGV SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QaT QVq.
Import extra.
Import ffi.
Import QT QJ Qom.
Import panSem.
Import QGV Qau Qa7 Qar Qlf Qad Qae QZ QQ QJ Q6q QT.
Import lemmas.
Import Qae Qad QQ Qab Qau Qar QiQ QZ Qfj Qbk Qaa.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QZ QgU QbX Qab Qau Qfq QaE Qa0 Qa7 Qbv Qbh QaC QaL Qae Qaa Qbi Qar Qao Qb1 QhX.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH QaE.
Import Qbs.
Import QA1 Qb14 Qb16 Q7X Qc4 QiG QbW.
Import QkZ.
Import Qfi QVq.
Import QZA.
Import QjA Qgv.
Import QXi.
Import Qk3 Qlf.
Import QhS Qeg Qms Qgq Qj0.
Import Q5a Q70 QjQ.
Import Qao Qa3 QnV QaZ Qbv.
Import Qb1 ProtectedGlobal.
Import QK1 QaN QIs Qha Q6q QcDN QhX Qfj Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI.
Import Qbb QaC Qbk Qbh QaL Qey Qbi QaQ QT QJ QQ Qae Qad Qab Qaa QZ Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QSM QGV.
Import Qyl QOH QQg QcF QbKS Qfx Qbs Qfp QSD.
Import QbW Qb3g Qbb QjQ.
Import QVq Qnr Q7X QbJB.
Import QaX QIm Qb1e QoA Qb1h Qb1a Qeg QE7 QEg Qkz QHq QbJp QDB QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV QaE Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QhX.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA QaL QaC Qau Qa0 QaT Qa7 Qbi Qb1 Qbv Qk3 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI Qad Qae Qbh Qaa QWs QcK Qb0l Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import QaZ Qao QZ Qiq QcDN Qv4 Q7z QcEJ QcET QcE2 QcE4 QcDm.
Open Scope N_scope.
  Lemma YhjA {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)(sz:N)owns old fresh warm:YZ s bs tx msg fence first owns ->owns kb sz ->w2n bs+80<=w2n kb ->w2n kb+sz<=w2n tx ->Yn s hp ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YvO s h hp Ptr H)as E;subst h.
unfold YiD in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
Theorem YhjB {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(jl next cnt:word 64):mapped s ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true -> (forall hp,Yn s hp ->w2n hp<=w2n next/\w2n next<=w2n Yy/\YSI s t hp next jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm Al Grow watch J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Alh&Cap&Grp).
destruct(Grow hp H)as(Lo1&Hi1&Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n jl \/w2n jl+YP<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
assert(Read:forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s h owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros h old fresh warm Hh Bl Tl Wl G0 a C;pose proof(YvO _ h hp Hh H)as Eh;subst h.
destruct(YhjA s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)as(Hi&Hole).
exact(Band a Hi Hole). }
destruct(Yhj9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp next jl YP Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>YhjA s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Kc:forall c,watch c ->memory t c=memory s c).
{ intros c Wc.
pose proof Fr as(FLo&FHi&_);change(2952790016<=w2n child)in FLo;change(w2n child+280<=2965299200)in FHi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
destruct Wc as[->|[->|[->|[->| ->]]]].
1-3:apply Write;[right|];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
all:apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ exact(YhhU s t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp next KR(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n jl+YP<=w2n a)by(intros ax Wax;lia).
exact(Yvn s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YEh s t tx fence StS Dm TG);intros cS LoS HiS;apply Band;[lia|right;lia]|exact(Yhis s t bs tx msg fence first owns jl YP hp next RT OwnLog JHi ltac:(lia)RdS H Ht Lo1 Dm Bm Band)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(YZ s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RT9.
pose proof RT9 as(h9&_&_&_&H9&_&_&_&_&_&_&_&Gbs9&Gts9&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs9 in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts9 in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YvO s x y Hx Hy);lia).
pose proof(YhiO s s bs tx msg fence first fenceR firstR _ mtrR RT9 RM Mono0)as RMs.
pose proof(Yrg s bs tx msg fence first _ _ RT9 RMs)as KR2.
pose proof(YhhU s t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp next KR2(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm)as KR2t.
pose proof(YdZ t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(YvO s x hp Hx H),(YvO t y next Hy Ht);exact(proj1 Span). }
pose proof(YhiO s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YAc s bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydc s hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhiJ s msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yj s msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf5t s msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yj in*;rewrite(Kc _ Wo);exact Sw.
- apply(YeM s t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,Y8 in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcEU.
Module QcEV.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV QdC Qau Qa7 Qar Qlf QU Qad Qae QOa QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QrW Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa0 QdC Qa7 QbA QbS QaC QaL Qae Qaa Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QbA Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import QxJ Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import QxJ Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QaZ QiG Qlf Q5a QDj Qat Qaa Qa0 QbA QaT QbW.
Import Qfi QgI Qdr Qau Qa7 Qbi Qar Qae QJ QZ Qad Qab QQ QT QU QaP QrW QqV.
Import QaQ QaL QaC Qcy QbS Qct QYd QpU Qk3 QkZ Qcv.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ QBq.
Import Qdr Qa0.
Import QOa SiteTracker.
Import QZA.
Import QjA Qbb Qgv.
Import QXi.
Import QcD8 QbLJ QbLN QdC Qcv Qk3 QTP Qb8r QcQ Qcy QbW Qfi Qat QbA QpU QgI QYd QrW Qa3 QnV Qa6 QaZ.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha QaT QbS.
Import QcDQ QbKX QqV QGV QSM Qlf QaQ QT QU QQ Qad QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab Qh8 Qct QZ Qa7 QaL Qau QaP Qbi QaC QjH Qar Q5a Q70 QjQ Qao Qaa.
Import QcDg Qv4 Qb4G Q7z QcDw QcE2 QcE4 QcDm.
Open Scope N_scope.
  Theorem YhjC {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbG s msg ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->Yf0m s dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG t msg) /\ YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybj s h r ->(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Linked Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd1 s hp(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfpK s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnK owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yrg s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcJ key(record_key_size spec)x ->exists b len,K b len/\YA b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhh3 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhhY s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Mut Linked Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &RCt&FrK).
destruct(YpM s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(YvO t top0 top Ht0 Ht)as E0;subst top0.
pose proof(Yd6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(YfnI s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(YdZ s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YvO s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydc s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybo s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yk7 s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhh4 item bq nq Ap)Cc). }
pose proof(proj1 Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfov s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YvO s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by exact(YDf s t ret M Run(Yaf false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcF s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yq index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YQZ s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfow s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd1 t top(YtC Ym7 written)[auth_row written a0;auth_row second b0]).
{ apply(YxZ s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcF s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YvO t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybo t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yj t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yj in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yq it2=Yq mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Ya8 t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhho s t t hp top X[auth_row written a0;auth_row second b0]mv Ym7 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(YdZ t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhh3 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfou t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcF t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(YdZ t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YMN s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YvO s h1 hp Hs1 H)as Ea;pose proof(YvO t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YvO s h hp Hh2 H)as Eh;subst h.
destruct(YhiJ s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Ya8 s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yq item<>Yq r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yq(os++fs))(map Yq wl)ND(Yq item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcF s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
Theorem YhjD {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 ->(record_offset spec<>16/\record_offset spec<>48) ->Yf0m s dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin Mut Off64 Off32 N1648 Linked Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhiP head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>YhjC s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin Mut Off64 Linked Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yep0 s t bs tx msg fence first owns false spec dst key value ret R0 Tin Off32 Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>YhiB s t bs tx msg fence first owns false spec dst key value ret R0 Tin N1648 Slot M T Kk V Run S0 P0)).
Qed.
End QcEV.
Module QcEW.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QZ QQ QJ Q6q QT.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Qau Qar QiQ QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qac Qaj QgU QbX Qab Qau Qfq QaE Qa0 Qa7 QbS QaC Qae Qaa Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import QkQ.
Import Qiq QSz Qaj QjZ QCy QRp QvH QaE.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf Q5a Qat Qaa Qa0 QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qfq QaE Qiq QkQ.
Import QkZ.
Import SiteTracker.
Import QZA.
Import QjA Qgv.
Import QXi.
Import Qb8r.
Import Qfi Qat Qa3 QnV QaZ Qac.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha QbS.
Import Qlf.
Import QhS Qeg Qms Qgq Qj0 Q5a Qao.
Import Q6q QcDN Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qaj Qdr QBq QgI.
Import Qbb QaC QaQ QT QJ QQ Qae Qad Qab QU Qaa QZ Qh8 Qhl QaX Qa0 Qar Qct Qa7 QaT Qau QSM QGV.
Import Qyl QOH QQg QbKS Qfx Qbs Qfp QSD.
Import Qb3g.
Import Qnr Q7X QbJB.
Import QIm Qb1e QoA Qb1h Qb1a Qeg QE7 QEg Qkz QHq Qgp QbJp QDB QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QpX Qlf Qct QZA QaC Qau Qa0 QaT Qa7 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp Qdu QaQ QjA Qar Qfi QgI QWs QcK Qb0l Qhl.
Import ProtectedGlobal.
Import QaZ Qao QcDN QQ Qaj QT QU QZ QJ QaZh QaN QaX QaE QaP Qom QqB Qae Qbb.
Import Qiq QbJ QcF Qac Qab QHn QbS Qaa Qad Qb8r QkQ QbLg Qv4 Q7z QcES QcDn QcEU QcEV QcDm.
Open Scope N_scope.
  Theorem YhjE {F}{ExtraR:word 64->N->Prop}(root:prog 64)(head start s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key val:word 64)ret(jl:word 64):mapped start ->reached root start(Yh guestFn_jset)s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord jl) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 -> (record_offset spec<>16/\record_offset spec<>48 ->Yf0m s dst) ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->(forall x,YcJ key(record_key_size spec)x ->exists b len,Kx b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Mst Reach Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG Tin Mut Off64 Off32 Linked Slot Fit QK T K V Run watch J(Js&KR).
pose proof(path_mapped _ _ _ _ Mst Reach)as Ms.
pose proof Js as((_& (Sc&_) &Tb&_) &_).
pose proof Tb as(hp&a0&b0&H&Al&Cap&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(YEt root start s t hp jl dst key val ret Ms H Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Log CapG T K V Reach Run)as(en&fin&rv&next&cnt&AtH&EvalH&End&_&Ten&Ken&Ven&AlN&Span&_&G&Dm&Bm&Write).
assert(Grow:forall h,Yn s h ->w2n h<=w2n next/\w2n next<=w2n Yy/\YSI s en h next jl).
{ intros h Hh;rewrite(YvO _ h hp Hh H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
destruct(YhjB head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR jl next _ Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm AlN Grow(conj Js KR))as(Jen&KRen).
assert(Ht:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(SlotEn:Yj en tx(record_offset spec)=Word dst).
{ unfold Yj in*;rewrite Write;[exact Slot| |];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ Mst AtH)as Men.
assert(Leaf:J fin/\YZ fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ assert(Dec:(record_offset spec=16 \/record_offset spec=48) \/(record_offset spec<>16/\record_offset spec<>48)).
{ destruct(N.eq_dec(record_offset spec)16)as[E|N1];[left;left;exact E|].
destruct(N.eq_dec(record_offset spec)48)as[E|N2];[left;right;exact E|right;exact(conj N1 N2)]. }
destruct Dec as[O1648|N1648].
- exact(Yhj4 head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin O1648 SlotEn Fit QK Ten Ken Ven EvalH Jen).
- pose proof(YfqG s en bs tx msg fence first owns hp next spec dst jl RT H Ht(proj1 Span)OwnLog Tin Slot(Linked N1648)Dm Bm(fun a Hi Away=>Write a(or_introl Hi)Away))as LinkedEn.
exact(YhjD head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin Mut Off64 Off32 N1648 LinkedEn SlotEn Fit QK Ten Ken Ven EvalH Jen). }
destruct Leaf as(Jf&KRf).
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))End).
exact(Yhi0 head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(YI _ _ _ _ EvalH Men)Pre Ord EqX(f_equal memaddrs End)(f_equal be End)(conj Jf KRf)).
Qed.
End QcEW.
Module QcEX.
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
Import Qat Qau Qa0 Qar Qfq QaC QaT Qa7 QU QQ QT QJ QaP QaQ QaE Qiq Qdr QbA QcF Qac Qab QHZ QHn Qv4 QbS.
Import panLang.
Import Q5v QEJ Q2g Qaj Qbs QbLh QNh Qdw.
Import extra.
Import ffi.
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU QQ QJ Q6q QT.
Import lemmas.
Import QQ Qaj Qab Qau Qar QiQ.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QU Qac Qaj QgU QbX Qab Qau Qfq QaE Qa0 Qa7 QbA QbS QaC Qar Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr.
Import QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QiG.
Import QaE Qiq.
Import QkZ.
Import SiteTracker.
Import QZA.
Import QjA Qgv.
Import QXi.
Import Qfi Qat Qa3 QnV Qac.
Import ProtectedGlobal.
Import QK1 QaN QIs Qha QbS.
Import Qlf.
Import QhS Qeg Qms Qgq Qj0 Q5a Qao.
Import Q6q QcDN Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qaj Qdr QBq QgI.
Import Qbb QaC QbA QaQ QT QJ QQ Qab QU Qh8 Qhl QaX Qa0 Qar Qct Qa7 QaT Qau QSM QGV.
Import Qyl QOH QQg QcF QbKS Qfx Qbs Qfp QSD.
Import Qb3g.
Import Qnr Q7X QbJB.
Import QIm Qb1e QoA Qb1h Qb1a Qeg QE7 QEg Qkz QHq QbJp QDB QbK7 QbJw QbJy QbEa QbEs QiQ Q6q QbA Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QpX Qlf Qct QZA QaC Qau Qa0 QaT Qa7 QbS QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp Qdu QaQ QjA Qar Qfi QgI Qac QWs QcK Qb0l Qhl.
Import ProtectedGlobal.
Import Qao QcDN QQ Qaj QT QU QJ Qab QaN QaX QaE QaP Qom QqB Qbb.
Import Qiq QbJ Qdw QbLg QZ7 QNh Qv4 Q2g Q7z QcDn QcEW.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
  Theorem YhjF {F}{ExtraR:word 64->N->Prop}(head en t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)key ret(jl:word 64):mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->YbC en jl ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in let Q:=fun u0:state 64 F=>J u0/\YZ u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(commit,en)=(Some(panSem.Return ret),t) ->Q en ->Q t.
Proof.
intros Map Key Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(Jn&Cap)Fit QK watch J Q Run Qen.
pose proof(proj1 Map)as Code.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhi0 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(P:=fun u0:state 64 F=>mapped u0 ->Q u0).
refine(Y1I en t P ret Map Run _ _ _(fun _=>Qen)(YI _ _ _ _ Run Map)).
- intros s z E Ps Mz.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-E;exact Mz).
exact(Same0 s z Ms(f_equal(fun x=>(memory x,globals x))E)(f_equal memaddrs E)(f_equal be E)(Ps Ms)).
- intros s z Ms Data Dom Byte Ps _;exact(Same0 s z Ms Data Dom Byte(Ps Ms)).
- intros b u v value Kind At Eval Pu _.
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Pu Mu)as Qu.
destruct Kind as[->| ->];[|pose proof(path_mapped _ _ _ _ Map At)as MuC;pose proof Qu as(((_&_&_&_) &_&StU&_) &_);destruct(evaluate_invariants _ _ _ _ Eval)as(DmU&_&BmU&_);exact(Same0 u v MuC(YRh u v value MuC(YemK u tx fence StU)Eval)DmU BmU Qu)].
pose proof Qu as(((_& (Sc&_) &_&_) &_) &_).
pose proof(proj1 Sc)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzb en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yyw en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ynz en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u jl).
{ split;rewrite Bind;first[exact Jn|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct Names as(Log&CapG).
exact(YhjE commit head en u v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR YZg tab key val value jl Map At Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows,YZg;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(unfold YZg;cbn;lia)ltac:(unfold YZg;cbn;discriminate) (fun N=>False_rect _(proj1 N eq_refl))Slot Fit QK Tab Ku Value Eval Qu).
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
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qae Qaa Qad QaN Qab QJ QQ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QPk QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qb1 Qa7 Qao Qbv.
Import panSem.
Import QGV Qau Qa7 Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qab QJ Qau QiQ Qbv Qae Qaa Qao Qb1.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA QDr Qb1 Qbv Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qau Qa7 Qae QJ Qad Qab QQ QT QaP.
Import QaQ Qk3 QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import Qk3 Qb1 Qbv QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import QPk Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a QVq Qh8 Qhl.
Import QaT.
Import QbMy QSM Qxe Qnr Q7X QGV Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM QGV Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA Qau QaT Qa7 QbMy Qb1 Qbv Qk3 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp QPk QQ Qdu QaQ QjA Qfi QgI Qad Qae Qaa QWs QcK Qb0l Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao QbN4.
Import QcDf Qv4 Q7z QcDh QcDm.
Open Scope N_scope.
  Theorem YhjG {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof Keep as Band.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yo by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhhn _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>YYr _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YAc _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(YYr _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Wb:forall a:word 64,w2n written<=w2n a ->w2n bs<=w2n a)by(intros ax Wax;lia).
exact(Yvn _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a(Wb a Wa)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YEh _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhhp _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YvO _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(YfuB _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(YfuC _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,Y8 in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEY.
Module QcEZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qaa QaN QQ Qac Qab QJ Qae Qbs Qad.
Import Parameters.
Import Base Classical.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qfx Qbs Qae Qaa Qad QaN Qab Qaj QJ QQ QT Qac QaI Qfp QU ProtectedGlobal.
Import Qhl QcQ QSD QPk QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QU Qac Qaj QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qa7 QcQ QjH Qao.
Import panSem.
Import QGV Qau Qa7 Qlf QU Qad Qae QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ QU Qae Qaa Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import QT QU QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Ql1 Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QcQ QEz Qdr QDu QFV QjH QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qae QJ Qad Qab QQ QT QU QaP.
Import QaQ QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import Qb3g.
Import Qars.
Import QatT QBq.
Import Qnr Q7X QbJB.
Import QIm Qb1e QoA Qb1h Qb1a QE7 QEg Qkz QHq QbJp QDB QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QZA QyQ Qer Qvv Qa3.
Import QhK QFK Qxe QaMp QPk Qdu Qfi QWs QcK Qb0l Qhl.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr QaX Qcw.
Import ProtectedGlobal.
Import QqB Qom.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr Qat Qaa Qab QU QaP Qp8 Qb2u.
Import Qaj Qac QbJ Qbb Qha.
Import Qa7 Qau QaT QQ Qae Qad QcQ QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import QcQ QjH Qha.
Import QAn.
Import QQb.
Import QaQ Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb QU Qao Qa6 Qaa QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU Qaa Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import Qaj QaX QgU QbX Qfq Qa7 QcQ QjH QQb QAn Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QaN QbY QSX.
Import QbO Qbr QaT Qau Qha QUg Qbb Q5a Qlf QT QJ QQ Qao Qbs Qab QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDU Qbs Qv4 Q7z QcEY QcDn QcDm.
Open Scope N_scope.
  Theorem YhjH {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in let Q:=fun u:state 64 F=>J u/\YZ u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_get_account)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),last) ->Q last) -> (forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_modify_state_commit)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return v),last) ->Q last) ->Q s ->Q t.
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr Run watch J Q Getter Commit Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhi0 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(R:=fun u:state 64 F=>mapped u ->Q u).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
exact(Same0 u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)(Ru Mu)). }
refine(Yhhe s t ret R R Ms(fun _=>Qs)Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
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
{ intros h Hh0;rewrite(YvO _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(YhjG head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx).
- intros en last v At Inh Ren Ev Ml;exact(Commit en last v At Inh(Ren(path_mapped _ _ _ _ Ms At))Ev).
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
Import QaU Qyl Qaq QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QJ QG QQ QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan QSD QWs QbS Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qai.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal Qav.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QgU Qan QbX Qab Qau Qfq QaE.
Import Qbs QbS QaC Qa7 Qct Qaq QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QQ QJ QaU Qoo Q6q Qav QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke Qav.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import QfH SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qav.
Import Classical.
Import QJ Qaq QU Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 Qav QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau QvH QaE.
Import ffi.
Import QA1 Qav Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ Qad QY Qab QQ QG QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq QaE Qiq.
Import QkZ.
Import QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qaq QY Qad Qac SiteTracker Qch QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Qav QG Qan Qah Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qoo Qke QaE Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QbJf QZA QbS Qch QyQ Qer Qvv Qa3.
Import QhK Qdj QFK Qxe QaMp Qdu Qfi QWs QcK Qb0l Qhl QfH.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw.
Import ProtectedGlobal.
Import QqB Qom QaU.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr QY Qat Qab QU QaP Qp8 Qct Qb2u.
Import Qaj Qac QbJ Qbb Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qaq Qad Qar QT Qa8 QcR QJ QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS Qadt.
Import Qha.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb QU Qao Qar Qa6 QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QaC QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr Qai.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QfH QeN Q1B.
Import QbF4.
Import QO2 QG QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU QY Qa5 Qab.
Import QaU Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU Qao QQ Qa6 Qgi QtQ Qbb Qa3 Q8W Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Q8W Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK QaU Qdu Qdj QjS QAk Qkh Qc4.
Import ProtectedGlobal Qav Qa8.
Import Qaj QaX QgU QbX Qfq QaE Qa7 Qct QcR Qa3 QnV QK1.
Import Qaq QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qah Qoo Qa6 Qan Qai QaN QbY QSX.
Import QbO Qbr QaC QaT Qau Qar QbS Qha QUg Qbb Q5a Qlf QG QT QJ QY QQ Qao Qbs Qab QU Qac Qad.
Import Parameters.
Import Qbs Qbb.
Import QGf ProtectedGlobal.
Import Qoo Q6q.
Import SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK Qav QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq Qaq QJ QY QaU QG Qad QbKQ.
Import Q7y QaT Qar.
Import Qaq ProtectedGlobal.
Import Qgq QcF QHn Qv4 Qbs Qfi QaQ QaC Qat QbS Qac QgI.
Import Qhl Q6q QcDN QQ QaN QaX QaE Qom QqB.
Import Qiq QbJ Qdw Qxe QpX QG Qke QcK QY QbJf.
Import QT QU Qao Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 QfH QaU Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Qoo QaU Q6q Qaq Qxe Qav Qan QG Qe3 QiY Qai Qc4 QT QU QaN QQ Qac Qab QJ QY Qad Qbs QbLe QcDT Qv4 Q7z QcEP QcEX QcEZ.
Open Scope N_scope.
  Lemma YhjI {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaS Y8o YfqE(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem YhjJ {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth Yi2 hs ->reached YeB st Yi2 hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi2 hs p u ->YbC u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in forall q xs u b ls rt o t,lreach Yi2 hs q u ->YN q(strlit "increment_nonce")xs ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\YZ call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(YbI _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Qch.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(YhjI call t o Mc Ev Fin)as[ret ->].
pose proof(Yhhc hs u q _ xs _ ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
refine(YhjH head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR ret Mc Pre Ord BsA ArrF BsW Fr Ev _ _ Live).
- intros x y v Rx Inh Qx Evx.
exact(Yhj0(Yh guestFn_increment_nonce)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH(Inh key Addr)Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rx Evx Qx).
- intros x y v Rx Inh Qx Evx.
pose proof(reached_trans _ _ _ _ _ _ Inside Rx)as Rvx.
pose proof(path_mapped _ _ _ _ Mc Rx)as Mx.
refine(YhjF head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx(Inh key Addr)Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK Evx Qx).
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
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qar Qfx Qbs Qae Qaa Qad QaN Qab QJ QQ QT QaI Qfp QU ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QU QgU QbX Qab Qau Qfq.
Import Qbs Qaa Qa7 Qct Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qab QJ Qau QiQ QU Qae Qaa Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qcm Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import Qcm QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qar Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 Qcm QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qau Qa7 Qar Qae QJ Qad Qab QQ QT QU QaP.
Import QaQ Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs Qfi QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qad SiteTracker Qae Qaa QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Qcm Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QZA QyQ Qer Qvv Qa3.
Import QhK QFK Qxe QaMp Qdu Qfi QWs QcK Qb0l Qhl.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr QaX Qcw.
Import ProtectedGlobal.
Import QqB Qcm QJj Qom.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr Qat Qaa Qab QU QaP Qp8 Qct Qb2u.
Import QbJ Qbb Qha.
Import Qa7 Qau QaT QQ Qae Qad Qar QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import QaQ Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qcm Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb QU Qao Qar Qa6 Qaa QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU Qaa Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import QaX QgU QbX Qfq Qa7 Qct Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QU QjF QbJ QrT QlW Qao.
Import MessageFields Qaa.
Import QGW.
Import Qab Qae.
Import Qa6 QT QaN QbY QQ QSX QJ.
Import QbO Qbr Qad QaT Qau Qar Qha QUg Qbb Q5a Qbj9 Q61 Qlf Qv4 Q7z QcEY QcDm.
Open Scope N_scope.
  Theorem YhjK {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->exists en fin,reached(Yh guestFn_set_code)s Yjc en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(Yjc,en)=(Some(panSem.Return ret),fin) /\Qab.Yl t=Qab.Yl fin/\ J en/\YZ en bs tx msg fence first(fun b len=>(owns b len \/Kx b len) \/(b=hp/\len=32)) /\ (forall x,YcJ hp 32 x ->YA hp 32 x).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run watch J(Js&KR).
pose proof Js as((_&_&Tb&_) &_).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YvO _ hq hp Hq H)as E;subst hq.
destruct(Yfqg s t hp clen st pad frontier ret Ms H Cap Clen KS Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&Names&Dm&Bm&Keep&Eu&Back).
assert(Ate:aligned 3(Yac hp(n2w 32))=true)by exact(Yl7 _ _).
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Lo Hi;apply Keep;[lia|left;exact Hi]).
pose proof KR as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YvO _ h1 hp H1 H)as E1;subst h1.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory en(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
apply Keep;rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);[lia|right;lia]. }
assert(Grow:forall h,Yn s h ->exists top,Yn en top/\aligned 3 top=true/\w2n h<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory en a=memory s a).
{ intros h Hh0;rewrite(YvO _ h hp Hh0 H);exists(Yac hp(n2w 32)).
split;[exact Top|split;[exact Ate|split;[lia|split;[exact(proj2 Span)|exact Band]]]]. }
destruct(YhjG head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KR Js)as(Je&_).
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split;[exact Je|split]]]]]]].
- exact(YgpH s en bs tx msg fence first hp(Yac hp(n2w 32))_ 32 ltac:(lia)KR(or_introl Pre)H Top Ate ltac:(lia)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
- intros x(j&Jj& ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(Yov hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QcEb.
Module QcEc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA Qat Qar Qfx Qbs Qae QZ Qaa Qad QaN Qab Qaj QJ QQ QT Qac QaI Qfp QU ProtectedGlobal.
Import Qhl QSD QPk QWs Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa.
Import lemmas.
Import QU Qac Qaj QgU QbX Qab Qau Qfq.
Import Qbs QZ Qaa Qa7 Qct Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QZ QQ QJ Q6q QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qau QiQ QZ QU Qae Qaa Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qcm Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import Qcm QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab QaQ QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 Qcm QaN QiG Qlf Q5a Qat Qaa QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QaQ Qct QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs Qfi QjA QcK Qb0l Qb3g QjQ QaN.
Import ProtectedGlobal.
Import QPk Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ Qad Qac SiteTracker Qae Qaa QU QZ.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 Qcm Qdu QpX Qaj QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QZA QyQ Qer Qvv Qa3.
Import QhK QFK Qxe QaMp QPk Qdu Qfi QWs QcK Qb0l Qhl.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr QaX Qcw.
Import ProtectedGlobal.
Import QqB Qcm QJj Qom.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a QjQ Qao.
Import Qdr Qat Qaa QZ Qab QU QaP Qp8 Qct Qb2u.
Import Qaj Qac QbJ Qbb Qha.
Import Qa7 Qau QaT QQ Qae Qad Qar QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import QaQ Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qcm Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb QU Qao Qar QZ Qa6 Qaa QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU Qaa QZ Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF QjQ.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import Qaj QaX QgU QbX Qfq Qa7 Qct Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QaN QbY QSX.
Import QbO Qbr QaT Qau Qar Qha QUg Qbb Q5a Qlf QT QJ QQ Qao QJj Qbs Qab QZ QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDP Qbs Qv4 Q7z QcEb QcEY QcDn QcDm.
Open Scope N_scope.
  Theorem YhjL {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen ptr st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Ya s(strlit "code")ptr ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in let Q2:=fun u:state 64 F=>J u/\YZ u bs tx msg fence first(fun b len=>owns b len \/(Kx b len \/(b=hp/\len=32)))in(forall en x y v tab desc,reached(Yh guestFn_set_code)s Yjc en ->reached Yjc en(Yh guestFn_jset)x -> (forall q,YcJ hp 32 q ->YA hp 32 q) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->Q2 x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q2 y) -> (forall en b x y v,reached(Yh guestFn_set_code)s Yjc en ->(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached Yjc en b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q2 x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q2 y) ->J s/\YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen Code KS Run watch J Q2 Publish Account Ps.
destruct(YhjK head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen st pad frontier ret Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run Ps)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&KRen&Words).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q2 x ->Q2 y).
{ intros x y Mx Eq Dm Bm;exact(Yhi0 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Q2en:Q2 en).
{ split;[exact Jen|].
refine(YdZ en bs tx msg fence first _ _ _ KRen).
intros b0 len0[O|[Kb|Hb]];[left;left;exact O|left;right;exact Kb|right;exact Hb]. }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2(proj1 Jen)))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(Q2fin:Q2 fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
refine(YhhX en Q2 tx ptr clen hp Men _ _ _(fun x y v tab desc R T K V S Qx E=>Publish en x y v tab desc Visit R Words T K V S Qx E) (fun b x y v Kind R Inh Qx E=>Account en b x y v Visit Kind R(fun key K=>Inh key(AddrEn key K))Qx E)fin ret Ts Hh CodeEn Hc Eu Q2en).
- intros x y My E Qx.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
exact(Same0 x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Qx).
- intros x(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm Nm High(Jx&KRx).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YvO _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(YhjG head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx). }
pose proof(YI _ _ _ _ Eu Men)as Mf.
destruct(Same0 fin t Mf(f_equal(fun z=>(memory z,globals z))Back)(f_equal memaddrs Back)(f_equal be Back)Q2fin)as(Jt&KRt).
split;[exact Jt|].
refine(YdZ t bs tx msg fence first _ _ _ KRt).
intros b0 len0[O|Kb];[left;exact O|right;left;exact Kb].
Qed.
End QcEc.
Module QcEd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK QOH QQg Qaw Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qad QaN Qdj QY Qab Qaj QJ QG QQ QN QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan QSD QWs QbS Qao Qxe Qlf QGV QFK QSM.
Import alignment.
Import Qai.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal Qav.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac Qaj QgU Qan QbX Qab Qau Qfq QaE Qa0.
Import Qbs QbS QaC Qa7 Qct Qaq QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad QQ QJ QaU Qoo Q6q Qav QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau QiQ QU QaC Qar Qao.
Import asm.
Import Qj6 Qke Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qad QY.
Import QaU Qaq Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import QfH SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 QaT Qau Qct QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qav.
Import Classical.
Import QJ Qaq QU Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 Qav QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT Qa0 QjZ QCy QRp Qar Qau QvH QaE.
Import ffi.
Import QA1 Qav Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat Qa0 QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar QJ Qad QY Qab QQ QG QN QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq QaE Qiq.
Import QkZ.
Import QZA.
Import Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC QaQ Q5a Qh8 Qhl Qa0 Qct.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 Qav QG Qan Qah Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qoo Qke QaE Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QbJf QZA QbS QyQ Qer Qvv Qa3.
Import QhK Qdj QFK Qxe QaMp Qdu Qfi QWs QcK Qb0l Qhl QfH.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw.
Import ProtectedGlobal.
Import QqB QJj Qom QaU.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr QY Qat Qab QU QaP Qp8 Qct Qb2u.
Import Qaj Qac QbJ Qbb Qha.
Import Qa7 QaC Qau QaT Qa0 Qaw Qan Qah QQ Qai Qaq Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS Qadt.
Import Qha.
Import QaQ QaC Qa0 Qau Qa7.
Import QaT Qa8 QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qad Qbb QU Qao Qar Qa6 QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import Qa0 QaC QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr Qai.
Import Qxp Qjt Qjd QjS.
Import Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QfH QeN Q1B.
Import QbF4.
Import QO2 QG QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU QY Qa5 Qab.
Import QaU Qj5.
Import Qa9F QEN Qa3D Qaj.
Import QAk.
Import Qaw Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK QaU Qdu Qdj QjS QAk Qkh Qc4.
Import ProtectedGlobal Qav Qa8.
Import Qaj QaX QgU QbX Qfq QaE Qa7 Qct QcR Qa3 QnV QK1.
Import Qaq QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE Qaw.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa0.
Import Qah Qoo Qa6 Qan Qai QaN QbY QSX.
Import QbO Qbr QaC QaT Qau Qar QbS Qha QUg Qbb Q5a Qlf QG QT QN QJ QY QQ Qao QJj Qbs Qab QU Qac Qad.
Import Parameters.
Import Qbs Qbb.
Import QGf ProtectedGlobal.
Import Qoo Q6q.
Import SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK Qav QT QU Qke QaMp Qaw Qah QaP QQ QWs QcR Qai Qaqz Qgq Qaq QJ QY QN QaU QG Qad QbKQ.
Import Q7y QaT Qa0 Qar.
Import Qaq ProtectedGlobal.
Import Qgq QcF QHn Qv4 Qbs Qfi QaQ QaC Qat QbS Qac QgI.
Import Qhl Q6q QcDN QQ QaN QaX QaE Qom QqB.
Import Qiq QbJ Qdw Qxe QpX QG Qke QcK QY QbJf.
Import QT QN QU Qao Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 QfH QaU Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Qoo QaU Qbs Q6q QJj Qaq Qxe QU QT QN QJ Qav Qad Qan QG QY QQ Qaw Qe3 QiY Qai Qc4 QcDT QbM0 QbEo Q28 Qv4 Q7z QcEP QcEX QcDn QcEW QcEc.
Open Scope N_scope.
  Lemma YhjM {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_set_code,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(Yh guestFn_set_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaS Y8o code_member(proj1 code_avoids_evm)(Yh guestFn_set_code)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem YhjN {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs edel depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth Yi2 hs ->reached YeB st Yi2 hs ->panSem.code edel=Yi ->reached Ycy edel Yi2 hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi2 hs p u ->YbC u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in forall q xs u b ls rt o t,lreach Yi2 hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\YZ call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Path)as Ru.
pose proof(YbI _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
destruct(YfUr edel u q xs b ls rt Cdel(reached_trans _ _ _ _ _ _ Rdel Ru)Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(YhjM call t o Mc Ev Fin)as[ret ->].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Yhhc hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
pose proof Live as(((_&_& (hp&a0&b0&H&Al&Cap&_) &_) &_) &_).
pose proof(Yfqk start call M(Yab _ _ _ D)RcallS)as KS.
assert(QK2:forall x,YcJ key 20 x ->exists b len,(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))b len/\YA b len x).
{ intros x W0;destruct(QK x W0)as(b1&len1&Kb&C);exists b1,len1;split;[left;exact Kb|exact C]. }
refine(YhjL head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen ptr Yc2 Yc1 YG ret Mc Pre Ord BsA ArrF BsW Fr FrB H Hlen Hcode KS Ev _ _ Live).
- intros en x y v tab desc Vis Rj Words T K V S Q2x Evj.
pose proof(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ Vis Rj))as Rvx.
destruct(JNames _ _ Rvx)as(Log&CapG).
pose proof Q2x as(_&KR2).
pose proof KR2 as(hx&_&_&_&_&_&Limx&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
destruct(Bnd hp 32(or_intror(or_intror(conj eq_refl eq_refl))))as(_&_&Hb).
assert(FitH:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
exact(YhjE Yjc head en x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 48 32 32 8)tab hp desc v jl(path_mapped _ _ _ _ Mc Vis)Rj Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(cbn;lia)ltac:(cbn;discriminate) (fun N=>False_rect _(proj2 N eq_refl))S FitH(fun q0 W0=>ex_intro _ hp(ex_intro _ 32(conj(or_intror(conj eq_refl eq_refl))(Words q0 W0))))T K V Evj Q2x).
- intros en b1 x y v Vis Kind Rb Inh Q2x Evb.
pose proof(Inh key Addr)as Ax.
pose proof(reached_trans _ _ _ _ _ _ Vis Rb)as Rcx.
pose proof(path_mapped _ _ _ _ Mc Rcx)as Mx.
destruct Kind as[-> | ->].
+exact(Yhj0(Yh guestFn_set_code)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH Ax Fit QK2 Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rcx Evb Q2x).
+pose proof(reached_trans _ _ _ _ _ _ Inside Rcx)as Rvx.
assert(Same0:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 -> (J x0/\YZ x0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))) ->J y0/\YZ y0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))).
{ intros x0 y0 Mx0 Eq Dm Bm;exact(Yhi0 head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx0 Pre Ord Eq Dm Bm). }
refine(YhjF head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx Ax Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK2 Evb Q2x).
Qed.
End QcEd.
Module QcEe.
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
Import Qau Qfq Qae QaL QaC QaT Qa7 QU QY QQ QT QJ QZ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QaC QZ QT QU Qiq QQ Qac Qab QaL Qae Qad QaQ QkZ QBq Qfi QVq QgI.
Import QGV Qaq SiteTracker QUs Qyi QaU QG ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM QaT QVq.
Import extra.
Import ffi.
Import QT QY QJ Qom.
Import panSem.
Import QGV Qau Qa7 Qlf QU Qad Qae QZ QQ QJ QaU Q6q QT.
Import lemmas.
Import Qae Qad QQ Qab Qau QiQ QZ Qfj.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import QaT QG QZ QU Qac QgU QbX Qab Qau Qfq Qa7 Qbv QaC QaL Qae Qao Qb1 QhX.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qul PlacedSites.
Import QwZ Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat.
Import SiteTracker.
Import QEc.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb17 Qb16 Q7X Qc4 QiG Qawf.
Import Qb4A Q7V Qb4j Qb4k.
Import Qb4l QkZ.
Import Qfi Qdr QVq QZA.
Import QjA QfD QgI Qbb Qgv.
Import QXi.
Import QTP QGV QSM Qlf QaQ QWu QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaL QaP.
Import Q5a Q70 QjQ.
Import QT QU QQ QZ Qao Qa3 QnV Qa6 QaZ Qac Qbv QG.
Import Qb1 ProtectedGlobal Qa7.
Import Qab QK1 QaN QIs Qaq Qad Qha QaC QaT Qau Qhl Qae Q6q QJ QaU QY QcDN QcDB QqV Qyi QhX Qfj QcD9 QcDc Qv4 Q7z.
Open Scope N_scope.
  Theorem YhjO {F}(hw head u t:state 64 F)ls(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgN head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0(fun b len=>b=key0/\len=24) /\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u0 msg) /\ YiQ u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yu1 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Yc6 u0 tx in J(set_locals ls(dec_clock u)) /\YZ(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 FW watch Outside J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
set(entry:=set_locals ls(dec_clock u))in*.
destruct(Yhhj head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcNl _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpM _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
assert(Kc:forall c,watch c ->memory t c=memory entry c)by(intros c Wc;exact(Kept c(Outside c Wc))).
split.
2:{ exact(YhhU entry t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp stop KR(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact Tbt|]]]|].
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YEh entry t tx fence StS Dm TG);intros cS LoS HiS;apply Kept;left;lia|exact(Yhhl head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args _ rt _ initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)RdS)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(YZ entry bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn entry x ->Yn entry y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YmC entry x y Hx Hy);lia).
pose proof(Yhh8 entry entry bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(Yrg entry bs tx msg fence first _ _ RTs RMs)as KR2.
pose proof(YhhU entry t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp stop KR2(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm)as KR2t.
pose proof(YdZ t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn entry h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(YmC entry x hp Hx H),(YmC t y stop Hy Ht);exact(proj1 Span). }
pose proof(Yhh8 entry t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YAc entry bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydc entry hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbW entry msg off ->YbW t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhh5 entry msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yj entry msg off=Word(Yq w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf5t entry msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yj in*;rewrite(Kc _ Wo);exact Sw.
- apply(YeM entry t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,Y8 in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcEe.
Module QcEf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY QN QT Qbm QaU QcK Qxe QUs.
Import SourceSemantics Parameters.
Import QGV QbJE Qfi QgI Qlf Qae Qad.
Import QpX SiteTracker QSM.
Import Q5a Qbb Qat Qao QcCy.
Import list.
Import pan_commonProps.
Import Qay Qan.
Import alignment.
Import Qau Qar Qfq Qae QaC QaT Qa7 QU QY QQ QN QT QJ QaP QaQ QaE Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QaC QT QU QaE Qiq QQ Qac Qab QN Qar Qae Qad QaQ QkZ QBq Qfi QbS QgI.
Import QGV Qaq SiteTracker QUs QaU Qct QG ProtectedGlobal Qlf QJ Qa7 Qau.
Import QSM QaT.
Import extra.
Import ffi.
Import QT QN QY QJ Qom.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QQ QJ QaU Q6q QN QT.
Import lemmas.
Import Qae Qad QQ Qaj Qab Qau Qar QiQ Qay Qai.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qac Qaj QgU Qan QbX Qab Qay Qau Qfq QaE Qa7 QbS QaC Qae Qar Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QN QU QaP Qao.
Import QaG Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QaU Qaq Qac.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat Qay QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qex Qkq.
Import Qae Qeg.
Import Classical.
Import QbJ Qom.
Import QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows.
Import Qa8.
Import Qiq QSz QjZ QCy QRp QvH QaE.
Import QA1 Qb14 Qb17 Qb16 Qb1L QiG.
Import QkZ.
Import QZA.
Import Qgv.
Import QXi.
Import QhS Qms Qgq Qj0.
Import QcR.
Import Qa3 QnV.
Import QK1 QIs Qha Q6q QcDN Qa6 QlW Qhi.
Import Qars.
Import QatT Qdr QBq QaP QqB.
Import QqW Qke QcCy QbJf.
Import QcDO Qyl QOH QQg QcF QbKS QaC Qat Qfx Qbs QaI Qfp Qai Qay QSD QUs.
Import QaG Qdj QWs Qfi QgI QaQ QjA QcK Qb0l Qb3g Qbb QbS QaN.
Import ProtectedGlobal.
Import Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw QGV Qlf Qau Qar Qa7 QbJB QbJE Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qex Qc4 QG Qan Qah Qdu QpX Qaj QaU Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke.
Import QSM QGV QaE SiteTracker Qc4.
Import Qex.
Import QdP Qp5.
Import QlW.
Import QjF QfC Q5a QZA QbS QyQ Qer Qvv Qa6 Qa3.
Import QhK Qdj QFK Qxe QaMp Qdu QaQ QjA Qfi QgI QWs QcK Qb0l Qbm Qhl QaU.
Import Qlf Qfx QaG QaI Qa5 QaR.
Import Qao FrameIterationWork.
Import Qbr QaX Qcw Qeg.
Import ProtectedGlobal.
Import QqB Qdr QY Qat Qab QU QaP Qp8 Qct Qb2u.
Import Qaj Qac QbJ Qbb Qay Qha.
Import Qa7 QaC Qau QaT Qaw Qan Qah QQ Qai Qaq Qae Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb QU Qao Qar Qa6 QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QaC QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qar Qbr Qai.
Import Qxp Qjt Qjd QjS.
Import Qn2.
Import Q8R QaQ QZ6 Qay QgA QmF QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b Qad QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QG QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU QY Qa5 Qab.
Import QaU Qj5.
Import Qbm Qa9F QEN Qa3D Qaj.
Import QAk.
Import Qaw Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao QQ Qa6 QaG Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK QaU Qdu Qbm Qdj QjS QAk Qkh Qc4.
Import ProtectedGlobal Qa8.
Import Qaj QaX QgU QbX Qfq QaE Qa7 Qct QcR Qa3 QnV QK1.
Import Qaq QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE Qaw.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qah Qa6 Qan Qai QaN QbY QSX.
Import QbO Qbr QbA8 Qn2 QaC QaT Qau Qar QbS QaG Qay Qha QUg Qbb Q5a Qlf QG QT QN QJ QY QQ Qao Qbs Qab QU Qac Qad Qae.
Import Parameters.
Import Qbs Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK QT QU Qke QaMp Qaw Qah QaP QQ QWs QcR Qai Qaqz Qgq Qaq QJ QY QN Qae QaU QG Qad QbKQ.
Import Q7y QaT Qar.
Import Qhl.
Import Qaq Qbm ProtectedGlobal QcK.
Import Qgq QcF QHn Qv4 Qbs Qfi QaQ QaC Qat QbS Qac QgI QcDN QQ QG QY QaN QaX QaE Qom QqB Qae.
Import Qiq QbJ Qdw.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import QaU Q6q Qaq Qxe Qan QG Qaw Qe3 QiY Qai Qc4 QT QU QaN QQ Qac Qab QJ QY Qae Qad QN Qbs.
Import QbJE QcDO QbJf Qex QcDY Qv4 Q7z QcEL QcDn QcEN QcEO QcEa QcEd QcEe.
Open Scope N_scope.
  Lemma YhjP f:YKi f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YKi,Yfip in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Theorem YhjQ input ctxt s0 k(head hs edel head0 depth after last:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl initial:word 64)(lower:N)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth Yi2 hs ->reached YeB st Yi2 hs ->reached QG.entry_call start YeB st ->panSem.code edel=Yi ->reached Ycy edel Yi2 hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcJ key 20 x ->exists b len,Kx b len/\YA b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yi2 hs p u ->YbC u jl) -> (forall p u,reached Yi2 hs p u ->YE u child) ->reached QG.entry_call start YgN head0 ->Ya head0(strlit "written")written ->Ya head0(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->lreach YgN head0 Yi2 hs ->Yn head0 initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun b len=>b=key/\len=24) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in let Q:=fun u:state 64 HostMemory.HostMemory=>J u/\YZ u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(Yi2,hs)=(r,last) ->YaZ r ->lower<=clock last ->Q hs ->Q last.
Proof.
intros D start AtD Eqd Lay RDh Rsth Visit Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB KeysB OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JW JNames ActiveAll Global0 W S Dist FWb LexBody Init InitCap watch Outside J Q Run Flow Cut Qhs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RDh)as RvS.
pose proof(path_mapped _ _ _ _ M RvS)as Mh.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhi0 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Writer:forall q f xs u b ls rt o t,YKi f=true ->lreach Yi2 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t).
{ intros q f xs u b ls rt o t Wf Lex Here Enter call Ev Fin Cut' Live.
pose proof(Yaa _ _ _ _ Lex)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ RvS Ru))as Mu.
destruct(YhjP f Wf)as[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- exfalso;pose proof(Yf0 _ _ _ _ _ xs Lex Here)as InA;rewrite(proj1 no_selection_calls_in_body)in InA;destruct InA.
- exfalso;pose proof(Yf0 _ _ _ _ _ xs Lex Here)as InA;rewrite(proj2 no_selection_calls_in_body)in InA;destruct InA.
- exact(Yhiy input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_introl eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhiv head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj2 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- exact(Yhiv head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj1 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- assert(KeyU:Ya u(strlit "authority")key).
{ destruct selection_shapes as(_&_&_&_&_&_&_&Keep).
unfold Ya in*;rewrite(Yjk _ _ _ _ _ Keep Lex);exact Auth. }
exact(YhjO head head0 u t ls child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR start q xs b rt o initial key M(Yab _ _ _ D)Global0 W S Dist(Yqu _ _ _ _ _ _ LexBody Lex)Here Enter Ev Fin Init InitCap KeyU FWb Outside Live).
- exact(Yhiy input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_intror eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhiz input ctxt s0 k head hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st D Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord q xs u b ls rt o t Lex Here Enter Ev Fin Live).
- exact(YhjN input ctxt s0 k head hs edel depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live).
- exact(YhjJ input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live). }
exact(YhhW hs last r Q lower Mh Run Flow Cut Same0(Yhix head start hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR lower M RvS Pre Ord Fr Own Outside Writer)Writer Qhs).
Qed.
End QcEf.
Module QcEg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg Qfi QgI QcF QaQ QbKS QjA QaC Qat Qar Qfx Qbs Qae Qad QaN Qdj QY Qab Qaj QJ QG QQ QN QT Qac QaI Qfp QU Qah Qai ProtectedGlobal.
Import Qhl Qan Qay QaG QSD QWs QbS Qao QUs Qxe Qlf Qbm QGV QFK QSM.
Import alignment.
Import Qay Qai.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QgU Qan Qel QbX Qab Qay Qau Qfq QaE.
Import Qbs QbS QaC Qa7 Qct QcR Qar Qao.
Import panSem.
Import QGV Qau Qa7 Qar Qlf QU Qad Qae QQ QJ Q6q QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qau QiQ QU QaC Qae Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import QaG Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import Qac.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qan Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QKk QEz Qdr QDu Qar QaT Qau Qct QK5 QaN QaX QgU Qel QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import Qan QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker Qac.
Import Qab QaC QbS QaQ Qa8 QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qar Qau Qae QvH QaE.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qfi QgI Qdr Qac Qau Qa7 Qar Qae QJ Qad QY Qab QQ QG QN QT QU QaP.
Import QaQ QaC QbS Qct QkZ.
Import pan_commonProps.
Import Qat Qfq QaE Qiq.
Import QkZ.
Import QUs QZA.
Import QaG Qdj QWs Qfi QjA QcK Qb0l Qb3g QbS QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qay Qbb QaC QaQ Q5a Qh8 Qhl Qct.
Import QaT.
Import QSM Qxe Qnr Q7X QGV Qlf Qau Qar Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg.
Import QN QT QJ QY Qad Qac SiteTracker Qae QU.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qan Qah Qdu QpX Qaj Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import Qa8 QSM QGV QaE Qay Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF Q5a.
Import QqW QeN SiteTracker.
Import QUs QpX QbJf QZA QaC QaT QbS Qel Qau Qa7 Qlf Q7X QaN QfC Qct QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK Qdj QFK Qxe QaMp QQ Qdu QaQ QjA Qar Qfi QgI Qac Qah QWs Qb0l Qbm Qhl QJ QaP QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao QG Qke QcK QY Qad Qae.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG QT QN Qfx QaG QaI QJ QY Qa5 QaR Qab QU.
Import Qao Qac FrameIterationWork Qaj.
Import Qbr QaX Qcw Qeg Qai.
Import QZ6 Qah QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 Qbm QfC QaN QqB.
Import QeN.
Import ProtectedGlobal QiQ.
Import QmF QbJ Qom.
Import QjA QgI Qa6 Qgv.
Import QXi QGV QSM Qlf QaQ Qaj QhS Qeg Qms Qhi Qgq Qj0 Qh8 Q5a Qao.
Import Qdr QY Qay Qat Qab QU Qac QaP Qp8 Qbb Qct Qb2u.
Import Qha.
Import Qa7 QaC Qau QaT Qan Qah QQ Qai Qae Qad Qar QT Qa8 QcR QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs QbS QaG Qadt.
Import Qha.
Import Qay.
Import QaQ QaC Qau Qa7.
Import QaT Qa8 Qel QcR.
Import Qbs.
Import QbO.
Import Qdj QaI.
Import Qaj.
Import Qf1 QaN Qva QG Qah.
Import ProtectedGlobal.
Import QY Qan Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb QU Qao Qar Qa6 QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QUR.
Import Qlf QiQ.
Import QDw.
Import QRx.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QaQ QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import Qbm QjS QAk Qkh QaX QbX Qfq QaE Qa7 Qct Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 QbY QSX.
Import QbO Qbr QbA8 Qn2 QaC QaT Qau Qar QbS QaG Qay Qha QUg Q5a Qel Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qagm.
Import QbKO Qdj QiY Qfx.
Import Qdu Qaj QaCl QbJ Qc4 QaI Qa8.
Import Qac Qan QgU QaN QhK QT QU Qke QaMp Qah QaP QQ QWs QcR Qai Qaqz Qgq QJ QY QN Qae QG Qad QbKQ.
Import Qao Q7y QaC QbS Qat QaT Qar.
Import Qhl.
Import Qdu Qab Qbm QQ QG Qac Qbs Qae QcF QaQ QU QN QT ProtectedGlobal QcK.
Import Qad QrT QDC QDB QJ QY QiQ Qaj Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDM QbIW QUs QGV QSM Q5a Qat.
Import Qhl Q6q Qaj QcDN Qxe.
Import Qfi QgI.
Import QpX SiteTracker.
Import QbJf.
Import ProtectedGlobal.
Import QqB Qbb QaP Qau Qa7 Qlf QG QT QN QJ QY QQ Qao Qbs Qab QU Qac Qad Qae.
Import Parameters.
Import Qgq QcF QHn Qv4 Qbs Qfi QaQ QaC Qat QbS Qac QgI QcDN QQ QG QY QaN QaX QaE Qom QqB Qae.
Import Qiq QbJ Qdw.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Q6q Qxe Qan QG Qe3 QiY Qai Qc4 QT QU QaN QQ Qac Qab QJ QY Qae Qad QN Qbs.
Import QbJf QcDL QcDM QcDZ QSM Qv4 Q7z QcEI QcDn QcEK QcEf.
Open Scope N_scope.
  Theorem YhjR input ctxt s0 k(head depth after edel:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib jl initial:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgN head ->reached QG.entry_call start YeB st ->reached YeB st YgN head ->reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya0 depth YgN head ->panSem.code edel=Yi ->reached Ycy edel YgN head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yh2=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached YgN head q u ->YE u child) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall hs,lreach YgN head Yi2 hs ->forall p u,reached Yi2 hs p u ->YbC u jl) ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->Yn head initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx in forall s o t,lreach YgN head Y2m s ->evaluate(Y2m,s)=(o,t) ->YaZ o ->lower<=clock t ->J s ->J t.
Proof.
intros D start Rhead Visit RtH AtD Eqd Lay RDH Cdel RdelH U P RoomW RoomN Sp BsH Keys ActAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames W S Dist FWs Init InitCap watch Outside J s o t Lex Run Flow Cut Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ _ Lex)as Rsite.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rhead Rsite))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
assert(Rtest:reached YgN head YD5 s).
{ pose proof Rsite as R1;rewrite Shape in R1;exact(reached_child _ _ _ _ _ _ R1(QJ.seq_left_run _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Rhead Rtest)as Rsel.
pose proof(reached_trans _ _ _ _ _ _ RtH Rtest)as Rtl.
pose proof(reached_trans _ _ _ _ _ _ RDH Rtest)as RD.
assert(EvAll:forall q u,reached YD5 s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child))by(intros q u Rq;exact(ActAll q u(reached_trans _ _ _ _ _ _ Rtest Rq))).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:YZ x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhi0 _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
assert(Flow0:forall o0 m,evaluate(YD5,s)=(o0,m) ->YaZ o0 ->lower<=clock m ->J m).
{ intros o0 m Sel Fl Lo.
exact(Yhir input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o0 Sel Fl Lo Js). }
refine(YhhT s t o J lower Ms SameJ _ _ _ Run Flow Cut Js).
- intros r m Sel Fl Lo _;exact(Flow0 _ m Sel Fl Lo).
- intros m Sel Lo _;exact(Flow0 None m Sel Logic.I Lo).
- intros m key r last Sel K Nz _ RunB FlB CutB.
pose proof(evaluate_clock _ _ _ _ RunB)as Cm;change(clock last<=clock m)in Cm.
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
pose proof(YhhQ head s(proj1 Mh)Lex)as Zero.
pose proof Js as((LayS&RestS) &PLs).
pose proof(Yhhh written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s m key Ms LayS Zero Sel K Nz)as LayK.
pose proof(conj(conj LayK RestS)PLs)as JsK.
destruct(Yhiu input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib key lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Sel ltac:(lia)K Nz JsK)as(Jm&KRm&Fit&Words).
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Guard:eval m YfkE=Some(ValWord(n2w 1))).
{ rewrite(YhhR m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof Lex as P0;rewrite Shape in P0.
pose proof(lrs _ _ _ _ _ _ P0(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(LexB:lreach YgN head Yi2 m)by exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
pose proof(Yaa _ _ _ _ LexB)as RB.
assert(QK:forall x,YcJ key 20 x ->exists b len,(fun b0 len0=>b0=key/\len0=24)b len/\YA b len x)by(intros x W0;exists key,24;split;[split;reflexivity|exact(Words x W0)]).
destruct(YhjQ input ctxt s0 k head m edel head depth after last child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key jl initial lower r D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDH RB)(reached_trans _ _ _ _ _ _ RtH RB)Visit Cdel(reached_trans _ _ _ _ _ _ RdelH RB)U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Sp(fun p0 u0 R=>proj1(Keys p0 u0 R))OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl(JNames m LexB) (fun p0 u0 R=>ActAll p0 u0(reached_trans _ _ _ _ _ _ RB R))Rhead W S Dist FWs LexB Init InitCap Outside RunB FlB CutB(conj Jm KRm))as(((LayL&RestL) &PLl) &_).
exact(conj(conj(YfoN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ LayL)RestL)PLl).
Qed.
End QcEg.
Module QcEh.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QZ QT Qao Qob QJ Qab Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QZ Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qdu QJ QT QUQ Qao QZ Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QT QJ QZ Qab QFK Qxe.
Import Q8S FrameIterationWork Qer Qgi QaI Qao.
Import Relations.
Import Qbr Qa5 FrameIterationWork Qer Qa3 QZ QaR QaI.
Import panSem.
Import QbF Qao QZ Qa3 Qab.
Import lemmas.
Import QT QaZ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QZ Qao Qa3 QnV Qa6 QaZ QJ Qae.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QT QJ QO2 QPC Qof Qsu QbJ QZ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QZ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import QaZ Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaI QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qbb Qao QZ Qa6 QT Qnr QaZ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QaZ QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae QaT QZ QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QaN Qab QbO.
Import QaI Qae Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QaZ QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QZ Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh.
Import QgU Qfq.
Import QnV QK1.
Import QUg QtQ.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import QbX.
Import QbY.
Import QtL.
Import Qh8.
Import Qha.
Import Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1.
Import QqB Qer Qvv Qa5.
Import QKQ QN1.
Import QhK Qb11 QcCm.
Import Qacy.
Import QaMx QZE QBb.
Import Qyl QOH QQg QcF QbKS QjA Qfx Qbs QaI Qfp QSD QWs.
Import Qdu QcK.
Import QaT.
Import Qxe QbO.
Import QaX Qa3 Qa6 QIc.
Import Qhl ProtectedGlobal.
Import QbJ QFK QbLX.
Import QpX SiteTracker.
Import Qbb Qat QSM Q6q QiQ QvH Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf.
Import Qdr Qau Qa7 Qae QJ QZ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq QkZ.
Import QZA.
Import QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qbb QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker Qae QZ.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import QSM Qxe Qc4 Qat.
Import QqW QeN SiteTracker.
Import QpX QZA QaT Qau Qa7 Qlf Q7X QaN QfC QaMp Qdu QjA QWs Qab Qb0l Qhl QJ QaP QT.
Import ProtectedGlobal.
Import QaZ Qao QZ Qke QcK Qae.
Import HostMemory.
Import QbCs Qa5 QaZ Qgv QfC QqB.
Import QeN.
Import QiQ.
Import QmF Qom.
Import QjA QSM Qlf Qao.
Import Qdr QaT Qau Qat Qab Qa7 Qp8 Qb2u.
Import Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qke QiY Qfx.
Import Qdu QaCl QhK QbJ QZ Qc4 QaI QT QgU QaN QaMp QaP QWs Qaqz Qgq QJ Qae.
Import Qao Q7y Qat QaT.
Import Qhl.
Import Qdu Qab Qbs Qae QcF QT ProtectedGlobal QcK.
Import QrT QDC QDB QJ QZ QiQ QaZ Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIW.
Import Qhl Q6q QcDN Qxe.
Import SiteTracker.
Import ProtectedGlobal.
Import QqB Qbb QaP Qau Qa7 Qlf QT QJ Qao Qbs Qab QZ Qae.
Import Parameters.
Import Qgq QcF QHn Qbs Qat QcDN QT QZ QJ Qab QaN QaX Qom QqB Qae.
Import Qiq QbJ.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Q6q Qxe Qe3 QiY Qc4 QT QaN Qab QJ Qae Qbs.
Import FunctionalExtensionality PropExtensionality.
Import QjA QBb Qfp QaI QbJ Qao Qfx Qbb QaZ QSM.
Import QT QJ QcF QaP.
Import QaT Qau Qbs Qae QZ Qab.
Import Q7z.
Open Scope N_scope.
  Lemma YhjS {F}(s t:state 64 F)tx:Yc6 s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yc6 t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yn;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yj;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
  End QcEh.
Module Q1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCX QaI Qag Qjq Qai QmW QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qae Qad Qah QU Q9X QoN QaX Qa4 QjL Qt2 Qgm QdR QY Qbt Qx5 Qwo QHf Qlf QbS QbW Qb3T QDE QZF Qfi QgI QaC Qg2 Qat Qbs Qbj Qba QaT QcCr Qq9 QbIN.
Import panSem.
Import QaT Qau Qbs Qae QU Qab.
Import finite_map alist.
Import QN QT QJ Qaf QaI QG Qaj.
Import asm.
Import Qaf QU QhK QfQ QaN Qa4 QdR QaX Qa3 Qa6 Qgm Qad Qaj Qbb QQ Qbt QbJ.
Import Parameters.
Import lemmas.
Import QoN QjL Qt2 Qag QIc Qac Qv4 QDE Qjq QcDa Q7z QcDd Qau Qbs Qlf Qfx.
Import QY Qba Qbj Qq9 QgI QSM Qxe SiteTracker.
Import Qwo QdR Qgm Qa4 QaX QBb QbKS Qao QcCr Qfi QhX QmW Qat QcDe QcCu Q2j QaE.
Open Scope N_scope.
  Definition YhjT {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc -> (exists bo arr pl rows n bs c protected,YOR start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160).
Lemma YhjU {F}(start:state 64 F)lower:YhjT start lower ->Yhgv start lower.
Proof.
intros Pk sc R T;destruct(proj1(Pk sc R T))as(bo&arr&pl&rows&n&bs&c&pr&Cat&BsA&_).
exists bo,arr,pl,rows,n,bs,c,pr;exact(conj Cat BsA).
Qed.
Lemma YhjV {F}(start:state 64 F)lower:YhjT start lower ->Yhgm start lower.
Proof. intros Pk sc msg R T M;exact(proj2(Pk sc R T)msg M). Qed.
  Definition YhjW {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\storage_before s tx fence/\Yc6 s tx/\w2n log+YP<=w2n arr+128.
Theorem YhjX {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YOR start sc bo arr pl rows n bs c protected ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 -> (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) ->YhjW o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA JB.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&Jsc&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&Cold&StB);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YA6 k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdO top fp sp C Ptr Ord Pre). }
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
pose proof(Y80 sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
assert(Jo:FLOOKUP(globals o)(strlit "journal")=Some(ValWord log)).
{ rewrite Go,(YA6 _ journal_alloc_key e mid YdO top fp sp C Ptr Ord Pre),Ge;exact Jsc. }
assert(So:storage_before o tx fence).
{ apply(YEh sc o tx fence StB).
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- apply Keys;cbn;auto.
- intros a Lo Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
assert(Rsc:Yc6 sc tx)by exact(Yhhm sc bs tx fence top Cold H ltac:(lia)).
assert(Ro2:Yc6 o tx).
{ apply(YGi sc o tx top stop Rsc H).
- unfold Yn;rewrite Go;exact(proj1 New).
- pose proof(proj1(proj2 OrdNew));lia.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- lia.
- intros a Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact(conj ArrF(conj Jo(conj So(conj Ro2(JB log Jsc)))))]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Theorem YhjY input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->YhjW o msg ->YhjW(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF&Jo&So&Ro2&JBo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&BsTx0&TxF0&FM0&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yap _ _ opening_heap_table(YfJ,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:Yfg3 o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeDt key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yap key _ C(YfJ,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YHp o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
pose proof(Yap _ _ opening_journal_table(YfJ,set_locals ls(dec_clock o))(proj1 Mo)opening_journal_check _ t Run)as Jt.
assert(Jp:FLOOKUP(globals prep)(strlit "journal")=Some(ValWord log))by(change(FLOOKUP(globals t)(strlit "journal")=Some(ValWord log));rewrite Jt;exact Jo).
assert(Sp:storage_before prep tx fence).
{ apply(YEh o prep tx fence So).
- exact Dom.
- change(FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals o)(strlit "ts"));apply Names;cbn;auto.
- intros a Lo Hi;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
assert(Rp:Yc6 prep tx).
{ apply(YGi o prep tx h h Ro2 Ptr Ht(N.le_refl _)Dom Byte);[lia|].
intros a Ha;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns.
exact(conj S(conj I(conj Low(conj Room(conj Regions(conj Packet(conj BsA(conj ArrF(conj Jp(conj Sp(conj Rp JBo))))))))))).
Qed.
End Q1C.
Module QcEi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCX QaI Qai QfQ QJ QG Qaj QQ QT Qfp QbJ Qah QU QaT Qau Qbs Qlf Qfx Qdj QaJ QaG.
Import QSM Qxe SiteTracker Qaq.
Import Qaw Qwo QdR Qgm Qa4 QaX QBb QbKS Qao Qat QZ.
Import ffi.
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qaj Qdu QaJ QbD QU.
Import Qoj QaG SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QZ QT Qao Qai Qob QJ Qab QG Qdj Qjd Qjt QQ Qah Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbO Qai Qaq QJ QbD QG QZ Qao QaG QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QaG QQ Qdu QbD Qaj QG QJ QT Qaq QUQ Qao QZ Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QU QaP Qao QaG QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ QbD Qaq Qaj Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG Qaw QaR Qah Qj5 Qa5 Qer QaJ QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah QU QZ Qab QFK Qxe Qaq Qai Qdj.
Import QaG Qaj Q8S FrameIterationWork Qer Qgi QaI Qao.
Import Relations.
Import Qbr Qai QaJ Qa5 FrameIterationWork QU QaG Qer Qa3 QZ QaR QaI.
Import panSem.
Import QbF Qao QZ Qa3 Qab.
Import lemmas.
Import QT QU QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 QaG.
Import FrameIterationWork.
Import Qzs.
Import Qai QT QU QQ QZ Qao Qa3 QnV Qa6 Qa4 Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QaN QIs Qaq QbD QCE.
Import Qbr.
Import finite_map alist.
Import QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ QZ Qao QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QZ QaR QfC.
Import Qa3 QfQ Qgi.
Import Qaq Qdj ProtectedGlobal.
Import QaJ Qke QiY QU QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd Qdj QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT QyY Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QU QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw QdR Qhl Qah QaJ Qeg Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX Qa4 QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 QfQ Qa3 Qgm Qwo QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qai Qbr QdR Qof QaX QaJ QaG Qgq QGW.
Import Q4O.
Import QyQ.
Import FrameIterationWork Qer QfQ.
Import Qvv.
Import ProtectedGlobal.
Import Qaj QaI QG Qah QbD Qaq QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF Qaw QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao QZ Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS QaG.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QbD QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl Qgm QdR QbJ Qbb Qha.
Import Qat.
Import Qai.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX Qa4 Qaq Qah QaT QG Qaw QZ QU Qaj QgU QaJ QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 QaT QaYI.
Import QG QaN Qab QbO.
Import Qdj QaI Qaj QaJ Qaq Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import Qaw Qah QPa QbD.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU QZ Qao QQ Qa6 QaG Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh.
Import QgU Qfq.
Import QnV QK1.
Import QUg QtQ.
Import Q6q.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import Qc4 QbX.
Import QbY.
Import QtL.
Import Qh8.
Import Qha.
Import Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1 QqB Qer Qvv Qa5.
Import QFK.
Import QKQ QN1.
Import QhK QfQ Qb11 QcCm.
Import Qacy.
Import QaMx QZE QaJ QBb QCX.
Import Qyl QOH QQg Qaw QcF QbKS QjA Qat Qfx QaN Qdj QaI Qfp Qah Qai ProtectedGlobal.
Import Qhl QaG QSD QWs.
Import QbD Qdu QcK.
Import QpX SiteTracker.
Import Qa7 QG QJ QT Qdr QaP Qxe Qa4 Qao Qlf QbO Q5a QcCx QaT Qau Qbs QU Qab QdR QaX Qa3 Qa6 Qgm Qaj Qbb QQ QbJ QIc Qaq QZ Q1C.
Open Scope N_scope.
  Theorem YhjZ input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhjT start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcO sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx w=Yx o ->reached YcO sc YhF e ->reached(YrI(strlit "process_message"))w YaA p ->lower+1<=clock p ->YhjW p msg.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOg _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(proj1(Warm sc Rc Early))as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA&JB).
pose proof(YhjX start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yab _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA JB)as Scan.
pose proof(YhjY input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
exact ScanP.
Qed.
Definition Yhja(fname:mlstring)(start:state 64 HostMemory.HostMemory)lower:=forall p s child msg bs pl rows n bo arr tx log buf fence first,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->YE p child ->YH child ->Yj p child 112=Word msg ->Yu1 p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child ->YhjW p msg ->Yhgp p msg ->forall en,reached preparation p Ya0 en ->Yx en=Yx p ->forall site args,YN site fname args ->YcQ Ya0 en(fun u=>Yu1 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)site fname args.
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
Import Qdr QG QN QJ QaT Qau Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG.
Import extra.
Import SiteTracker QbJ Qb7.
Import Qgs Qbg.
Local Definition price_site(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "check_transaction")|_=>false end.
Local Example admission_after_output:forallb(cut_entry Yig price_site YvT)(functions guestAst)=true/\ Yft Yig price_site YvT QG.entry_call=true/\ Yft Yig price_site YvT Yf1=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcEj.
Module QcEk.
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
Import Qagg QaD QT Qaar QU QQ Qac QJ Qab Qbl QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagh QdO Qbl QcE Qaa QbXT QCA.
Theorem Yhjb {F} root(start b t:state 64 F)balance hp rv:mapped start ->reached root start(YgNU balance)b ->Yn b hp ->w2n hp<=w2n Yy ->YgNW b balance ->evaluate(YgNU balance,b)=(Some(panSem.Return rv),t) ->exists mid,reached root start YxB mid/\evaluate(YxB,mid)=(Some(panSem.Return rv),t) /\ YdTa b mid hp(Yac hp(n2w 56)) /\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\ Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YaE _ _ b t rv(eq_refl:falls_through Y0F=true)Run)as(u&Copy&Rest).
destruct(YdTc b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(YaE _ _ u t rv(eq_refl:falls_through(YgNT balance)=true)Rest)as(mid&Put&Commit).
assert(Width:forall v,eval u(YgNS balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YEY]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgNV u _ _ v Ev);lia. }
set(off:=YgNR balance);assert(Small:off<=8)by(unfold off,YgNR;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yo;pose proof(w2n_lt Yy);lia).
destruct(YM8 _ _ u mid None _ 32(Ybh u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yy);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeUT u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QcEk.
Module QcEl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qar Qay Qat Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJh Qbj QT.
Import QaN Qwl ProtectedGlobal Qak QD1.
Import QHG QiG Qfn Q9o Qbw.
Import extra.
Import SiteTracker QbJ Qb7.
Import QbXT Qaar QbXU Qxv Qbs QVl Qb34 QcEk.
Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrA balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(YrA balance)s YxB mid/\ evaluate(YxB,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\ YcH bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YA b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yif tx storage s ->Yif tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrA balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgNW b balance).
{ intros Bal x X;apply(YgNZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhjb _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y1N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YekW bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcEl.
Module QcEm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq QbA Qad Qae QbC QcJ Qar.
Open Scope N_scope.
Import Qcy Qau QbM Qa7 QbW QeW Qb3Q QT0 Qdr QQ.
Import Parameters.
Import QH9.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:let builder:=BuilderKeyBuffer buf in mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log -> (forall nm,List.In nm[strlit "bs";strlit "ts";Yaf false;strlit "bal_accounts"] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M(G&Ext&Xapart) (h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Align Span Before Past Aft Fl D B W Names.
destruct G as(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yn in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof(Names _(or_intror(or_intror(or_introl eq_refl))))as Name.
pose proof(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))as Accounts.
assert(Limit:w2n log+YP<=floor)by lia.
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YP).
{ left;unfold Ybz;right;right;right;left;right;auto. }
assert(Bo:YoE s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|lia]]. }
assert(Tf:YoE s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Ydn s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YP base len Journal Seg)as Out.
unfold YA in Cell;unfold YU in Out;apply W;lia. }
destruct(Ye9W s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
split.
{ split.
- exists next,old,fresh;split;[exact Ht|split;[exact Align|split;[lia|split;[lia|split;[lia|]]]]].
rewrite(Names _(or_introl eq_refl)),(Names _(or_intror(or_introl eq_refl))).
split;[exact Bs|split;[exact Ts|split;[exact Bt'|split;[exact Tt'|split;[exact Unique|split;[exact After|]]]]]].
intros base len Reg;specialize(Bounds base len Reg);lia.
- split.
+intros top P base len Reg;unfold Yn in P;rewrite Ht in P;injection P as<-;pose proof(Ext hp H base len Reg);lia.
+intros top xs ys P Bl Tr All;destruct(YqQ t next top bs tx _ _ old fresh xs ys _ _ Bt' Tt' After Bl Tr All)as(<- & <-).
exact(Xapart hp old fresh H Block Tx Gr). }
exists next,parts,records,zones;split.
- exact(YemC s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(YqQ s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yn in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(YqQ t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yf3 s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Ydn s hp r base len Ready Seg).
unfold YA in Cell;apply W;lia.
Qed.
End QcEm.
Module QcEn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq Qa0 Qae Qaa Qar QZ.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QcEm QkQ QI9 QT QeW Qab QJ QU Qay QaT Qac.
Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,extra b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0e(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code en fin false row tab key value rv Le Ce Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body)as(Lf&Cf&Keep).
split;[change(YcH bs pl rows n bo arr tx log buf extra(Yl t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_&_&Hi);destruct W;lia|exact Away].
Qed.
End QcEn.
Module QcEo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx Qho QaE Qiq QbA Qa0 Qae Qaa QbC QcJ Qar QZ.
Open Scope N_scope.
Import Qau QbM Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QcEm QkQ QI9 QT QeW Qab QJ QU Qay QaT Qac Qb2j.
Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ forall storage,Yj s tx 32=Word storage ->Yj t tx 32=Word storage/\Yj t storage 56=Yj s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0e(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Ycxu en fin rv(proj1(path_mapped _ _ _ _ M At))Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal(@globals _ _)Frame)).
rewrite Gf,(Names(strlit "journal")ltac:(cbv[Yxu List.map List.In];tauto)), (Names(strlit "journal_cap")ltac:(cbv[Yxu List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:Yj en tx 32=Word storage).
{ unfold Yj;rewrite Write;[exact Slot32| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YekU bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))as(Stable&Root).
change(Yj(Yl t)tx 32=Word storage/\Yj(Yl t)storage 56=Yj s storage 56).
rewrite Frame;split;[exact Stable|];change(Yj fin storage 56=Yj s storage 56);rewrite Root.
pose proof Layout as((h&os&fs&Hp&_&_&_&_&_&_&_&Trs&_&Group&_) &_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Trs InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj s tx 32=Word(Yq q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(Seg:YV q(Yq q)88)by(left;auto).
pose proof(Ydn s hp q _ _ Ready Seg)as(_&LimitQ).
assert(Jr:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx log YP).
{ left;unfold Ybz;right;right;right;left;right;auto. }
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold YU in Away.
unfold Yj;apply Write;rewrite Addr,Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcEo.
Module QcEp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq QbA Qa0 Qar QZ.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QI9 QT QeW Qab QJ Qay QaT QcEn QcEo QDu Qa0 Qaz.
Import extra.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YE3 TransactionWrite expr out,s)=(None,t) ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ (forall storage,Yj s tx 32=Word storage ->Yj t tx 32=Word storage/\ Yj t storage 56=Yj s storage 56) /\ forall b len a,extra b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YE4 TransactionWrite)=Some(ValWord tab))by(exact(YDb s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Lz&Cz&Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Jz&Capz&Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End QcEp.
Module QcEq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq QbA Qa0 Qar QZ.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QI9 QT QeW Qab QJ QU Qay QaT QDu QaD Qa0.
Import extra.
Import QcEp Q8a QbPw Q2g Qdg Qaav Qaj Qaar QSj QaD QcE QhD.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcH bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ Yj s tx 32=Word storage/\ Yej s storage.
Theorem ordinary_sender_commit(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\sender_commit_invariant v/\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,Yej,Yj,kept in*;rewrite Mem,Gl;auto 9. }
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd2o P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg1M P key Data _ _ s t val ret M(Build s M Inv ltac:(intros b len a X Y Z;reflexivity))Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold sender_commit_invariant,Yej;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y29 u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRh u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma sender_commit_frame(u v:state 64 F):Yl v=Yl u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ Yj(Yl v)tx 32=Word storage/\Yej(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxB,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAn(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd2u s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q(sender_commit_frame s en Entry Inv)A V Body)as(I&W).
pose proof(eq_trans(Yj6 _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(Yl t)a=memory(Yl s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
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
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ QY QaT Qau Qar Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Q5N Q69.
Import extra.
Import SiteTracker QbJ Qb7.
Import QbXT Qbs QVl QcEl QcEq QbXt QaE QtZ.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price(YrA balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yif tx storage s ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\ forall b len a,regions b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YYC start price lower bo M(Yab _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yv0 input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit)as(Ifin&W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]]. intros base len a R InWord Away;change(memory(Yl t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.
Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price(YrA balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yif tx storage s ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ forall b len a,regions b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv&_&_&W).
exact(conj Inv W).
Qed.
End QcEr.
Module QcEs.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qar Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import Q7R Q6X QaN ProtectedGlobal Qak QD1.
Import Qku Q8y QHG QiG Qpl Q8a Q5N Qbp Q69 QaW.
Import extra.
Import Q47 Qbf QaXj QdL SiteTracker QxA QeP Qih QbJ Qb7.
Import Qb31 Qb2l QIY Qbs QbXt QaE Qdg QcEr Qb35 QRU Qt9 Qex QcT QVl Qb30 QbXT.
Local Abbreviation cut:= (before_mark YeU Yqb).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YQf allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YrA balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YrA balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem ordinary_edits_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf1 price(YrA balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrA balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Yf1 price Ysu u ->evaluate(Ysu,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAr _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAq _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYC start price lower bo M(Yab _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yif tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlG cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeS cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6X YeU Yqb s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yda _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf0 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjk _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ysu,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(YekW bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb2 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y0Q _ s pair(proj1 Ms)YQf allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply YdrC;exact(YcqY cut s pair p Sp).
Qed.
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) ->inv s ->inv e/\ forall b len a,regions b len ->YA b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YA b len a ->w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.
Theorem ordinary_edits_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf1 price(YrA balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrA balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) -> (forall u v r,reached Yf1 price Ysu u ->evaluate(Ysu,u)=(Some(panSem.Return r),v) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(intros b len[[_ Hi]|[-> ->]];lia)Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.
Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed(fun _=>True)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(auto)ltac:(auto)ltac:(auto)Init Logic.I)).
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
Import QH9 QI9 Qdr QeW QcR Qan Qai QG QN QJ Qae QaT Qau Qar Qay Qat Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qbs QT.
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q9o.
Definition Yhjc(extra:word 64->N->Prop) (pl bo b:word 64) (len:N):=extra b len \/ (b=pl/\ len=64) \/ (b=bo/\ len=72).
Lemma Yhjd {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcH bs pl rows n bo arr tx log buf extra s ->YcH bs pl rows n bo arr tx log buf(Yhjc extra pl bo)s.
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
Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall off,List.In off[48;56] ->Yj t pl off=Yj s pl off) /\ (forall off,List.In off[56;64] ->Yj t bo off=Yj s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C(Fit&Cover)Name Run Cut.
pose proof(Yhjd s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=Yhjc extra pl bo)in*.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len[R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia]. }
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv D At Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_&_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yj;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcEt.
Module QcEu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr Qah QQ QG QN QJ Qaf QY QaT Qau Qar Qay Qat Qaa QZ Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qbs QT QcEt Q47 QbXY QgC Qlh Qol Qag Qel Qaw QxA.
Theorem Yhje {F}(s t:state 64 F)rv bs pl rows n bo arr tx log buf extra:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->extra(YD bs)64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n bo ->w2n(YD bs)+64<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) -> (forall off,List.In off[48;56] ->Yj t pl off=Yj s pl off) /\ (forall off,List.In off[56;64] ->Yj t bo off=Yj s bo off).
Proof.
intros M L Own Key PlFit KeyLow BoFit TxFit Run.
pose proof(Yhjd s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=Yhjc extra pl bo)in*.
destruct(YekS bs pl rows n bo arr tx log buf reg s t rv M Lh(or_introl Own)Key KeyLow TxFit Run)as(_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yj;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yhjf input ctxt s0 k m s t rv pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Ydm false)m ->reached(Ydm false)m Ysu s ->Yh6 start pl ->evaluate(Ysu,s)=(Some(panSem.Return rv),t) ->forall a,w2n pl<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Path Digit Run a A.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgNh start m M(Yab _ _ _ D)(YG6 _ _ D)At)as(_&ws&Hp&W).
assert(Name:FLOOKUP(globals s)Yh2=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key Yh2 YLN(Ydm false)=true)Path));exact W. }
apply(YeOU start s t ws rv M(reached_trans _ _ _ _ _ _ At Path)Name Run a).
specialize(Digit ws Hp);lia.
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
Import QH9 Qdr QeW QQ QG QN QJ QY QaT Qau Qay Qat Qaa QZ Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q5N Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QxA QbJ Qb7.
Import Qb31 QcEu QgC QtZ Qp8 QhH.
Definition YTq {F}(s t:state 64 F)pl bo:= (forall off,List.In off[48;56] ->Yj t pl off=Yj s pl off) /\ (forall off,List.In off[56;64] ->Yj t bo off=Yj s bo off).
Lemma Yhjg {F}(s u v:state 64 F)pl bo:YTq s u pl bo ->YTq u v pl bo ->YTq s v pl bo.
Proof.
intros(P&B)(P' &B');split;intros off I;[exact(eq_trans(P' off I)(P off I))|exact(eq_trans(B' off I)(B off I))].
Qed.
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->reached QG.entry_call start(Ydm false)m ->reached(Ydm false)m checked_account_tail s ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->YTq s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>YTq s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yj;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcH bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(YoU input ctxt s0 k out _ u D Out Visit)as(owner&Bs&Sk).
pose proof Lu as((_&_&_&_&_&_&_&_&B&_) &_);rewrite B in Bs;injection Bs as<-.
pose proof(Yv0 input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(YD bs)64)by(left;split;[apply active_key_region|lia]).
apply(Yhjg s u v pl bo Wu).
exact(Yhje u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia)Key ltac:(lia)Cr). }
assert(Price:forall(u v:state 64 HostMemory.HostMemory)r,reached checked_account_tail s Ysu u ->evaluate(Ysu,u)=(Some(panSem.Return r),v) ->YcH bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(Yhjg s u v pl bo Wu).
pose proof(Yhjf input ctxt s0 k m u v r pl D At(reached_trans _ _ _ _ _ _ Path Visit)Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt arr);lia);lia. }
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key D Out Site Floor Low Buf ltac:(lia)Tx Data Code Price Run(conj L(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_&_&W).
exact W.
Qed.
End QcEv.
Module QcEw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QY QaV QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaV Qut Qbg.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import QcR Qj3 QiT QlB QDF Qb7 Qm0 Qd2.
Theorem Yhjh input ctxt s0 k out p u pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out p u ->Ybc start pl ->exists nib,FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start At Later Order;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycv5 input ctxt s0 k st D Reach)as(bs&nib&B&Nib&Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
exists nib;split.
- rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Reach)Stable Full));exact Nib.
- apply Order;exact(eq_trans(eq_sym(Y5q input ctxt s0 k st D Reach))Nib).
Qed.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku Q8x Q8y QHG QiG Q0d Q8a Q5N QUL Q69 Q9o Qbw.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 QIY Qb32 Qxv.
Local Abbreviation mark:=(Yfu "acct").
Definition second_account_site:=match first_before mark YeU Ytz with Some q=>q|None=>Skip end.
Import Qb35 Qb34 QVl Qdg QcEt QcEv QcEw Qd2.
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Ytz p ->caller_path YeU Yee e Ytz p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcH bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->Yif tx storage p ->exists bound,reached Ytz p Yqb bound/\ caller_path YeU Yee e Yqb bound/\ Ya bound(strlit "sender")key/\YcH bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage bound/\ (Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->YTq p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.Qb35.shape_checks as(First&Pure&Slots&Shape).
destruct(YwO mark YeU _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9a _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRf YeU Yee e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqb eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFp input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(Ee:Yif tx storage en).
{ change(Yif tx storage s);unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(Yhjh input ctxt s0 k out _ en pl D Out Here Ord)as(nib2&N2&Nb).
rewrite Nib in N2;injection N2 as<-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nb Sp ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(YTq p z pl bo);apply(Yhjg p en z pl bo);[|exact Cells].
change(YTq p s pl bo);split;intros off I;unfold Yj;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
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
Import QH9 Qdr QQ QN QJ QbA Qa0 QaT Qau Qar Qay Qat QZ Qab QU Qac QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import QauW Qp8 Qbb.
Import panLang.
Import QT Qez Qct.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 QVl Qb2j Qdg.
Section CodeStorage.
Variable storage:word 64.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcH bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma Yhji(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Yif tx storage s ->Yif tx storage t.
Proof.
intros M Layout Own Bound Addr Run(Sl&Rt).
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,extra b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Yov addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(SlE:Yj en tx 32=Word storage)by(change(Yj(Yl en)tx 32=Word storage);rewrite Entry;exact Sl).
destruct(YekU bs pl rows n bo arr tx log buf extra en fin false row(Yq item)addr(n2w 1)rv Le Member Se Me T K V Fit Query Body storage SlE ltac:(discriminate))as(Sf&Root).
change(Yif tx storage(Yl t));rewrite Exit;split;[exact Sf|].
change(Yj fin storage 56=Word(n2w 0));rewrite Root;change(Yj(Yl en)storage 56=Word(n2w 0));rewrite Entry;exact Rt.
Qed.
Theorem Yhjj(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->w2n tx+72<=w2n storage ->Yif tx storage s ->Yif tx storage t.
Proof.
intros M Layout Own Key Low Bound Run Above E.
destruct(YeB1 s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory t=memory s);exact E.
- pose proof(YekQ s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof Layout as((hp&_&_&H&_) &_).
pose proof(YekV bs pl rows n bo arr tx log buf storage extra s u hp(w2n tx)Layout H(N.le_refl _)Above E(fun x Lo _=>Around x(or_intror(ltac:(lia):w2n addr+52<=w2n x))))as Eu.
pose proof(Yhji u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Eu)as Em.
unfold Yif,Yej,Yj;rewrite(f_equal fst Final:memory t=memory mid);exact Em.
Qed.
End CodeStorage.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QTL.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69 Q0c Qfn Q9o QSt Qbw QjN QaW.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb2q Qb31 QVl Qb34 QcEy QhH Qp8 Qb30 Qdg QtZ Qb7.
Local Example first_check_lookup:YekL=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(Yfu "acct")[strlit "sender"]check=Some YekL/\ arithmetic_prefix(Yfu "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->Yif tx storage s ->YcH bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yg9 _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykm _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9a _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YekM input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:Yif tx storage en).
{ change(Yif tx storage seen);unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory seen=memory s);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia)ltac:(lia)Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->Yif tx storage u ->Yif tx storage v).
{ intros u v Mem E;unfold Yif,Yej,Yj;rewrite Mem;exact E. }
assert(CodeWatch:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcH bs pl rows n bo arr tx log buf regions u ->Yif tx storage u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->Yif tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(YoU input ctxt s0 k out _ u D Out Visit)as(block&Global&Key).
pose proof Lu as((_&_&_&_&_&_&_&_&BlockName&_) &_);rewrite BlockName in Global;injection Global as<-.
pose proof(Yv0 input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(YD bs)64)by(left;split;[apply active_key_region|lia]).
exact(Yhjj storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own Key ltac:(lia)ltac:(lia)CodeRun Above Eu). }
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,YcH bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->Yif tx storage u ->Yif tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h&_&_&H&_) &_).
exact(YekW bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia)Above Eu(fun a L _=>High a L)). }
destruct(ordinary_admission_suffix_observed(Yif tx storage)input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)ltac:(lia)Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest(conj Lm(conj Cq Em)))as(Lt&Ct&Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(Yif tx storage(Yl t));rewrite Frame;exact Et.
Qed.
End QcEz.
Module QcF0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69 Q0c Qfn Q9o Qbw QjN QaW.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb2q Qb31 Qp8 Qb30 Qb7.
Local Example first_check_lookup:YekL=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(Yfu "acct")[strlit "sender"]check=Some YekL/\ arithmetic_prefix(Yfu "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcEt QcEv QcEw Qd2 QgC.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->reached QG.entry_call start(Ydm false)m ->reached(Ydm false)m check s ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->YTq s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yg9 _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykm _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9a _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yhjh input ctxt s0 k out _ seen pl D Out(reached_trans _ _ _ _ _ _ Site Seen)NOrder)as(nib&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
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
change(YTq s(Yl t)pl bo);rewrite Frame.
apply(Yhjg s q last pl bo);[|exact Tail].
change(YTq s mid pl bo).
apply(Yhjg s en mid pl bo);[|exact Head].
change(YTq s seen pl bo);split;intros off I;unfold Yj;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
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
Import QH9 QI9 Qdr QeW QcR Qan Qai QG QN QJ QaT Qau Qar Qay Qat Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QTL.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Q5N Q69.
Import extra.
Import SiteTracker QbJ Qb7.
Import QbXT Qbs QVl QcEr QcEt QcEv QcEw Qd2.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price(YrA balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yif tx storage s ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YTq s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(Yhjd s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=Yhjc regions pl bo)in*.
assert(Qh:query_owned reg key).
{ destruct Q as(F&Cover);split;[exact F|intros a W;destruct(Cover a W)as(b&len&R&In);exists b,len;exact(conj(or_introl R)In)]. }
assert(EF:forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros en nib At Nib NB b len R;destruct(Yhjh input ctxt s0 k out _ en pl D Out At NOrder)as(other&Name&Bound).
rewrite Nib in Name;injection Name as<-. destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia. }
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg D U P Out Price Site Bo Journal EF ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)as(_&LogStart&LogEnd&W).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold Yj;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcF1.
Module QcF2.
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
Import QH9 QI9 Qdr QeW Qan Qai QG QN QJ QY QaT Qau Qay Qat Qaa QZ Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Import QHG QiG Q5N Qbp Q69.
Import extra.
Import SiteTracker QxA QbJ Qb7.
Import Qb2l QIY Qbs Qb35 QVl QbXT.
Local Abbreviation cut:= (before_mark YeU Yqb).
Import QcEs QcF1 QcEv QcEu QgC Qd2.
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached QG.entry_call start(Ydm false)m ->reached(Ydm false)m Yf1 price ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->YTq s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>YTq s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yj;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Edit:forall balance u v r,reached Yf1 price(YrA balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrA balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name(L&Scan&Empty)Exec Time W.
apply(Yhjg s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time). }
assert(Blob:forall u v r,reached Yf1 price Ysu u ->evaluate(Ysu,u)=(Some(panSem.Return r),v) ->watch u ->watch v).
{ intros u v r R Exec W;apply(Yhjg s u v pl bo W).
pose proof(Yhjf input ctxt s0 k m u v r pl D AtM(reached_trans _ _ _ _ _ _ FromM R)Digit Exec)as Keep.
destruct Init as(((hp&_&_&H&_&_&_&_&_&_&_&_&_&_&Bnd) &_) &_).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End QcF2.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qay Qat Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qku.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q5N Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 Qb2l QIY.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb32 QcEs QcEx QcEz QVl QbXt QcEv QcF0 QcF2 Qd2 QgC.
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 p ->caller_path YeU Yee e Yf1 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e/\ (forall m,reached QG.entry_call start(Ydm false)m ->reached(Ydm false)m Yf1 p ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->YTq p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep).
destruct(YRf YeU Yee e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")YaeQ Ytz eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb32.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb32.YelE p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Yf1 p Ytz bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut SB ltac:(lia)ltac:(lia)Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)as(q&Seen&Way&Send&Lq&Cq&Eq&QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YYC start p lower bo M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf1 p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached Yf1 p check en)by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value D U P Out Here Run ltac:(lia)Rm(reached_trans _ _ _ _ _ _ From AtEn)Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(Yhjg p q e pl bo).
+apply(Yhjg p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
Qed.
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
Import Qdr QeW Qai QQ QG QN QJ Qae Qa0 QaT Qau Qat Qck Qaa QZ Qab QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT QT.
Import QaN Qol ProtectedGlobal Qak QD1.
Import QSG.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Qpl Q0d Qd9 Qdg Qc0.
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydm false)m ->caller_path mark YD6 alloc(Ydm false)m ->lower<=clock m ->mapped first ->Yn0 start first bo arr ->Ylp bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc0.fresh_tx_call pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->Ya2 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ exists storage,Yj alloc tx 32=Word storage/\ Yej alloc storage/\ w2n tx+72<=w2n storage/\ forall hp,Yn m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
destruct(YPm start pre m M B Site Fresh)as(base&h&Low&Step&Ts&Hp&Al&Size&Tables).
pose proof Group as(_&_&_&_&_&_&_&_&_&T&_);rewrite T in Ts;injection Ts as<-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(YcR1 _ _ _ _ _ row I Tables)as(storage&stop&After& ((_&Sl) &Room&ks&ns&ord&half&Layout&Head&Root&Rest) &End).
rewrite Step in After. exists storage;unfold Yej,Yj.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite Yo by(pose proof(w2n_lt h);lia);lia|rewrite Yo by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite Yo by(pose proof(w2n_lt h);lia);lia|rewrite Yo by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold Yn in H;rewrite Hp in H;injection H as<-;lia].
Qed.
End QcF4.
Module Q8z.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qae QbM QbA Qa0 QaT Qau Qat Qck Qaa QZ Qab QU QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qku.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Qpl Q0d Q5N.
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import Q69 QcF4 Qdg Qc0.
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydm false)m ->lower<=clock p ->caller_path price Yf1 p(Ydm false)m ->mapped first ->Yn0 start first bo arr ->Ylp bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc0.fresh_tx_call pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->exists key storage,let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ YcH bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ Yj p tx 32=Word storage/\Yej p storage/\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Hp&Sender&Transfer).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M(Yab _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)as(G&C&storage&Sl&Rt&Order&_).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h&sk&hdr&tab&_&_&_&Ord&_) &_);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit&Q&L&Sc&Words).
destruct G as(h&os&fs&H&Al&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&Uq&Gr&B).
unfold Yn in H;rewrite Hp in H;injection H as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj alloc tx 32=Word(Yq q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydn alloc key q(Yq q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Bound).
rewrite<-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _(conj _ Order))))))).
- unfold Yj;rewrite Words;[exact Sl|rewrite Yo by(pose proof(w2n_lt key);lia);lia|rewrite Yo by(pose proof(w2n_lt key);lia);lia].
- unfold Yej,Yj;rewrite Words;[exact Rt|rewrite Yo by(pose proof(w2n_lt key);lia);lia|rewrite Yo by(pose proof(w2n_lt key);lia);lia].
Qed.
End Q8z.
Module QcF5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ QaT Qau Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QUL.
Import extra.
Import SiteTracker QbJ.
Import QIY QHG QiG QcEv Qp8.
Lemma Yhjk {F}(s t:state 64 F)bs pl rows n bo arr cells c:Ylp bo arr pl rows n bs cells s ->Ylp bo arr pl rows n bs cells t ->cells c ->YTq s t pl bo.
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
Import QUL.
Local Example admission_sender_local:spine_slot YeU(strlit "sender")Yf1=true.
Proof. vm_compute;reflexivity. Qed.
End QcF5.
Module QcF6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QeW QQ QN QJ QaT Qau Qay Qat Qck QZ Qab Qac QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Qev QoJ.
Import extra.
Import SiteTracker QbJ.
Import Qgs Qcb Qag QeB Qa8 QHG QiG Qaw6 QYc Qev QcD Qce Qbx QaE Qew QtL.
Theorem Yhjl {F}(pre e:state 64 F)p bs pl rows n bo arr tx log buf c dir floor:mapped pre ->reached Yag pre p e ->installed_key_address e ->YJ1 pre bo arr(n2w 0) ->YbR pre bo arr pl rows n bs c ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor -> (forall off,List.In off[48;56] ->Yj e pl off=Yj pre pl off) -> (forall off,List.In off[56;64] ->Yj e bo off=Yj pre bo off) ->YJ1 e bo arr(n2w 0) /\YbR e bo arr pl rows n bs c.
Proof.
intros M Path(owner&Owner&Key)Out(Payload& (idx&Journal) &Ix&h0&d0&parts&records&zones&buf0&floor0&_&_&_&_&_&KeyEnd&_)J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0&PlLow&PlHigh&RowsLow&RowsHigh&P48&P56).
pose proof Group as(h&os&fs&Hp&_&Limit&_&TxFit&Bs&_);rewrite Bs in Owner;injection Owner as<-.
destruct Journal as(hp&sk&actual&block&old&_&K0&J0&Cap0&Low&Before&End&Gap&_&Bl).
rewrite J in J0;injection J0 as<-.
destruct Bl as(Bb&_&Sponge&_&_&Sep&_);rewrite B0 in Bb;injection Bb as<-.
destruct initialized_tail_checked as(_&_&_&_&_&SkClosed&_).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)by(exact(proj2(Yaj _ _ SkClosed _ _ _ _(proj1 M)(eq_refl:keeps_key sk_key Ydu Yag=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as<-.
destruct journal_globals_fixed as((_&Jclosed) & (_&Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yaj _ _ Jclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ Cclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal_cap")Ydu Yag=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))by(change(FLOOKUP(globals e)Ybt=Some(ValWord buf));rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _(proj1 M)(eq_refl:keeps_key Ybt YhK Yag=true)Path));exact Buf).
destruct Out as(_hp&_sk&_block&_tab&_&_&_&_& (Bo&BoFit&_&Fields) &_).
assert(Fe:Ypa e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "bo")YnT Yag=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj(ltac:(lia):w2n arr+128<=w2n h)Limit))|]].
intros off v I;destruct(Fields off v I)as(Small&Dom&Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto]. }
destruct(YeEk e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab&R).
assert(JournalE:YFl e bo arr(n2w 0)).
{ exists h,(YD bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(YcxG _ _ _ _ JournalE)|].
unshelve refine(YeEm e bs pl rows n bo arr tx log buf c dir floor Group Scan _(ex_intro _ _ JournalE)Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj(eq_trans(PlCells 48(or_introl eq_refl))P48) (eq_trans(PlCells 56(or_intror(or_introl eq_refl)))P56))))))).
Qed.
End QcF6.
Module QcF7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qat QaN QHG Qw9.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
End EnvironmentStage.
End QcF7.
Module QcF8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qab QT.
Open Scope N_scope.
Import Qar Qcb.
Import QiG.
Import Qa7 Qau QoQ QbC QaT Q1R QA1 Qb2N QYc.
Theorem Yhjm {F}(s:state 64 F)bs pl rows n bo arr c:YbR s bo arr pl rows n bs c ->YejT s bs(w2n bs+80).
Proof.
intros(_&_& (hp&log&buf&items&idx&_&_&_&_&_&_&Repr&Gr&_) &_)row tab I Slot.
destruct(YeEj s bs _ _ row Repr I)as(item&Member& (_&Eq) &_).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base&_) &Apart).
assert(Sep:YU(n2w 88)(w2n bs+80-88)(Yq item)88).
{ apply Apart;[unfold YEf,Ybz;do 5 right;auto|left;auto]. }
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End QcF8.
Module QcF9.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qcb Qbk QRL QcF8 Qb2N Qpb QTj Qcy Qau QbM Qbh QdC QoQ QiG Qae QJ Qan.
Open Scope N_scope.
Theorem Yhjn {F}(e site:state 64 F)bs pl rows n bo arr ws prop:YbR e bo arr pl rows n bs ws ->w2n YG<=w2n bs ->Yelw e site -> (forall h a,Yn e h ->w2n YG<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->YuI e bs prop ->YuI site bs prop.
Proof.
intros Cat Low((hp&top&He&Ht&Cap) &Reach&Dom&Byte&Globals)Words Sep.
pose proof(Yhjm e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_&_& (h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_) &_).
unfold Yn in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(YaU site bs)(block_rows++[YaJ])items).
{ refine(ProofBatch0075.QTj.YedJ e site bs hp items ltac:(lia)Dom _ Bind).
intros a[Lo Hi];apply(Words hp a He);lia. }
assert(G:Yd1 site hp(YEf bs pl rows n log bo arr buf)items).
{ apply(YxZ e site hp hp _ items Group(N.le_refl _)Dom Byte).
intros item b len a I Seg[Left Right].
pose proof(Ydn e hp item b len(proj1(proj1 Group item I))Seg)as Span.
pose proof(YejU e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(Yvp site last hp bs _ xs items Slots Bt Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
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
Import Qck Qg2 Qdi QaC Qar Qau QbC Qa0 Qbh Qat QcJ Qae Qbk QaT.
Open Scope N_scope.
Import QH9 Qcy Qay Qa7 Qjj QGU.
Import List.
Import ListNotations.
Definition Yhjo {F}(s:state 64 F)bs arr:=forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->Yeh4(YD bs)arr(old++fresh).
Theorem Yhjp {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcH bs pl rows n bo arr ts log buf reg s ->reg(YD bs)(w2n bo-w2n(YD bs)) ->reg bo(Ydk bo arr) ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr ->Yhjo s bs arr.
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)Gap Rec Lo Hi tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as<-.
destruct(YqQ s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_&_&St&_).
unfold YV,YIS,Yth in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Ydk in*;lia.
Qed.
Theorem Yhjq {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) -> (forall hp old fresh,List.Forall2(YaU e bs)(block_rows++[YaJ])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yd1 e hp(YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->Yeh4 base arr(old++fresh)) ->Yn e fence ->88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->forall msg first,YNR site msg fence first ->YaV site bs tx msg fence first(YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\YeiA site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first(top&warm&Top&Al&Lim&Room&Before&End&Rows&Pair&Distinct&Low).
exact(YeiB e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.
Definition Yhjr {F}(e:state 64 F)bs pl rows n bo arr base:=forall tx log buf,Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->forall hp old fresh,List.Forall2(YaU e bs)(block_rows++[YaJ])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yd1 e hp(YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->Yeh4 base arr(old++fresh).
Lemma Yhjs {F}(e:state 64 F)bs pl rows n bo arr:Yhjo e bs arr ->Yhjr e bs pl rows n bo arr(YD bs).
Proof.
intros Gap tx log buf(h&old&fresh&H&_&_&_&_&_&Name&_)hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End QcFA.
Module QcFB.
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
Import QaJ Qol Qan QIY Qlf Qae Qar Qb16 QiG Qa4 Qb1L QD1 QRv QaN.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached Ykh a Yuk sn ->child_run Yuk sn YMb s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YA(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab).
Definition warming_key_count {F}(a:state 64 F):=exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a/\warming_listed_rows a.
Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached Ykh a Yuk sn ->child_run Yuk sn YMb s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YA(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YL9 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)).
Example ordinary_message_cuts:first_before Yl4 YnH(Ydm false)=Some Ykh/\ first_before YeU Yl4(Ydm false)=Some Yee.
Proof. vm_compute;split;reflexivity. Qed.
Import QA1 QGU Qb3K QRL Qb3J QmW QZ Qaa.
Import Parameters.
Definition Yhjt {F}(e:state 64 F)lower:=forall a,caller_path Yl4 Ykh a Yee e ->lower<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yj e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0).
Theorem Yhju {F}(e site:state 64 F)msg first fence:Yn e fence ->YNR site msg fence first ->Yej3 site msg(Yels e) ->Yj site msg 24=Word(n2w 0) ->warming_origin e site msg -> (forall a,caller_path Yl4 Ykh a Yee e ->clock site<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yj e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0)) -> (forall a u,caller_path Yl4 Ykh a Yee e ->Yn a msg -> (forall h,Yn e h ->w2n h<=w2n msg) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->Yeis u(clock site)(fence+n2w 152)%w) ->Yht site msg fence.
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
exact(proj1(Yell a sn s1 msg tab M Ha Limit At Edge Htab)fence Named).
- unfold Yj in*;apply eq_trans with(memory a(fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite Yo|rewrite Yo|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];change(dimword 64)with 18446744073709551616 in*;change scratchStart with 2952790016 in*;lia.
Qed.
End QcFB.
Module QcFC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb2D Qck Qdi QaC Qar Qau QbC Qa0 Qbh Qat QbS QcJ Qae QbM QT0 Qbk Qad QaT.
Open Scope N_scope.
Import QGU.
Theorem Yhjv {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm(extra:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Ya2 e bs pl rows n bo arr tx log builder -> (forall hp old fresh,Yn e hp ->List.Forall2(YaU e bs)(block_rows++[YaJ])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yd1 e hp(YdC(Ybz bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall r,List.In r(old++fresh) ->Yau extra r) ->Yn e fence ->Yn site top ->aligned 3 top ->w2n top<=w2n Yy -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n fence) ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->List.Forall2(YaU site msg)message_access_rows warm ->Yd1 site top(fun _ _=>False)warm ->List.NoDup(map Yq warm) -> (forall r,List.In r warm ->w2n first<=w2n(Yq r)) ->YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ YeiA site bs tx fence.
Proof.
intros builder(h&old&fresh&H&A&L&Before&End&B&T&Bl&Tr&ND&G&Bounds)Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as<-.
set(reg:=YdC(Ybz bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
assert(Cells:forall item b len a,List.In item(old++fresh) ->YV item b len ->YA b len a ->memory site a=memory e a).
{ intros item b len a In Seg[Lo Up];destruct(proj1 G item In)as(Ready&Apart).
destruct(Ydn e h item b len Ready Seg)as(Begin&Stop).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;unfold Ybz;right;right;right;right;right;auto|exact Seg]).
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in*;destruct Prefix;apply Keep;lia. }
destruct(Ye9W e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G(N.le_refl _)ltac:(pose proof(w2n_lt h);lia)ltac:(pose proof(w2n_lt h);lia)Dom Byte ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])Cells)as(BlS&TrS&Old).
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:Yd1 site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size[Reg|Ex]Seg;[exact(proj2(proj1 Old item I)b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(Yei9 site h first top extended(old++fresh)warm Protected ND(fun b len O=>proj2(proj2(Range b len O)))ltac:(lia)ltac:(lia)Warm Unique Low)as(Full&Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R&Apart);split;[exact R|].
intros b len d size[[O|New]|Rec]Sg;apply(Apart b len d size);try exact Sg;unfold Yai,extended;tauto.
- intros b len[[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len(or_intror Rec))];try lia.
Qed.
End QcFC.
Module QcFD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qdi QaC Qau Qat Qae QaT.
Open Scope N_scope.
Import QH9 QGU QcFC.
Theorem Yhjw {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:YcH bs pl rows n bo arr tx log buf extra e ->Yn e fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YNR site msg fence first ->YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len) /\YeiA site bs tx fence.
Proof.
intros(Group&Bounds&Sep)Fence D B Bs Ts Keep(top&warm&Top&Al&Max&Start&Msg&Fit&Bind&Warm&Unique&Low).
exact(Yhjv e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep Fence Top Al Max(Bounds fence Fence)Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.
Import QRL Qb3J Qlf Qb36 QU QUL QZ QdZ.
Theorem Yhjx {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:YcH bs pl rows n bo arr tx log buf extra e ->Yn e fence ->Ya e(strlit "sender")sender ->Yca 20 extra sender ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YNR site msg fence first ->warming_origin e site msg ->let regions:=fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in Yj site msg 16=Word sender/\Yca 20 regions sender/\YaV site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender(Fit&Cover)D B Bs Ts Keep Tables(a&Path&_&M&Ha&Limit&_&Header&_)regions.
split.
- refine(Yelm a site msg sender M Ha Limit _ Header).
unfold Ya;rewrite(Yym _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(Yhjw e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End QcFD.
Module QcFE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcb QKr QeW Qc0 Qck Qat QG QN QT QJ QQ Qai Qol.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Y1g {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(YTj system)s ->evaluate(Qc0.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YTj system)s(Ydm system)mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya2 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(Ye9z start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeDV start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qat Qck QZ Qab QU QcQ QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qku QHG QiG Qpl Q5N QUL.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qgs Qbg QaV QXx QcEj QcF3 Q8z QVl Qag QeB Qa8 QRv QHG QcEv QbXZ Qd2 QgC Qp8 QbXt QUL QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbX Qc0 Qcb QZ Qab Qol QiG QP9 Qck Qat QeW QaN.
Import Parameters.
Import Qcb QeW Qc0 Qck Qat Qak QG QN QT QJ Qaf QQ QY Qai Qol QcF5 QHG QcFE.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot YeU(strlit "sender")Yf1=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YUe {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag s ->evaluate(Qc0.fresh_tx_call,s)=(None,mid) ->lower<=clock mid -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells s ->Ylp bo arr pl rows n bs cells mid/\YeXz bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0&H0)Low(Out&Cat).
assert(At2:reached QG.entry_call start(Seq Qc0.fresh_tx_call(Ydm false))s)by exact At.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_& (idx&h&key&log&hdr&tab&_&_&_&_&Klo&Before&End&_) &_).
assert(Bo:88<=w2n bo)by lia.
pose proof(Ycxj start s mid lower bo arr(n2w 0)M B Site U P ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(Ye9z start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(Y1g start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))as(tx&log0&buf&dir&floor&_&_&_&Fl&Buf&Al&Tx&Group&Scan&_).
exists tx,log0,buf,dir,floor;auto 8.
Qed.
  Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcH bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage e/\ Ya e(strlit "sender")key/\ (Yh6 start pl ->Ybc start pl ->YTq pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1g start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUe start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfu "price")YeU(Ydm false)=Some Yf1)by(vm_compute;reflexivity).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Tail Cut BoP Jp ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Code Fit Q Sender Order(conj L(conj Cs(conj Sl Rt))))as((Le&Ce&Ee) &Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12(split;[assumption|]).
split;[unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(Yhjg pre m e pl bo(Yhjk pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(Yhjg m p e pl bo).
- exact(YgNj input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia)Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(YYC start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&entryLog&Before&EndLog&Names).
destruct(Names _ _(reached_root _ _))as(_&_&Named).
destruct(YoU input ctxt s0 k out _ p D Ro Site)as(owner&Owner&Key).
pose proof L as((_&_&_&_&_&_&_&_&BsP&_) &_).
rewrite BsP in Owner;injection Owner as<-;rewrite Key in Named;injection Named as<-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia)Arr).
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
Import QH9 QI9 Qdr QQ QN QJ QaT Qau Qar Qay Qat Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import QhH QauW Qp8 Qbb QI9.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 QVl Qb2j Qb2u Qb2t Qb2s QTL QcDC.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation layout:=(YcH bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma Yhjy(s t:state 64 F)key:layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n addr)52 ->YD7 s tx key ->YD7 t tx key.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=Ynn(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply Yegr;[exact Al|pose proof(w2n_lt hp);lia]).
refine(Yeku s t tx key ltac:(rewrite Gl;reflexivity)Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(Yekz bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b&len&Owner&Lo&End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(_&Away).
specialize(Away addr 64 b len(active_key_region bs pl rows count bo arr tx log builder)Seg).
unfold YU in Away;lia.
Qed.
Theorem Yhjz(s t:state 64 F)key rv:mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->YD7 s tx key ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YD7 t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(YeB1 s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- refine(Yeku s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(YekQ s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(Yhjy s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(YhhA bs pl rows count bo arr tx log buf extra u mid key(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Q Su)as Sm.
refine(Yeku mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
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
Import QH9 QI9 Qdr QeW Qah QQ QG QN QJ QY QbM QbC QaT Qau Qar Qay Qat Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QTL.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69.
Import extra.
Import Qb2q Qb30 Q47 Qbf QaXj QdL SiteTracker QxA QeP Qih QbJ Qb7.
Import Qb2u Qb2t Qb2s QcFG Qp8 QhH QtZ.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YQf allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhk0 input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YD7 u tx key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 key ->w2n tx<=w2n key ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(YD7(Yl v)tx key);rewrite Fr;exact W]. }
assert(Calls:YlG checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeS _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Yda _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key D Out Inner Cell Buf Early End L Scan Exec)as(Lz&Cz&_);refine(conj Lz(conj Cz _)).
destruct(YoU input ctxt s0 k out(Yh guestFn_get_code)en D Out Inner)as(block&Name&Key).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&_) &Ext&_).
rewrite Bs in Name;injection Name as<-.
pose proof(Yv0 input ctxt s0 k out(Yh guestFn_get_code)en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply Yegr;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(Yhjz bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key ltac:(lia)ltac:(lia)Q W Exec).
left;split;[apply active_key_region|lia].
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ysu,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&Ts&Blk&Tr&Unique&Gr&Range) &Ext&_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(Yeku en z tx key ltac:(rewrite Ts,Tz;reflexivity)Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply Yegr;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(Yekz bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b&len&Owner&Lo&Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q&I&Bytes&Seg)]];try lia.
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydn en hp q b len Ready Seg)as(B&EndB).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold Ybz;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(Yb2 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);refine(conj Lz(conj Cz _)).
refine(Yeku en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame(Yl t)t eq_refl).
refine(Y0Q _ s pair(proj1 Ms)YQf allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply YdrC;exact(YcqY checked_account_tail s pair p Sp).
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
Import QH9 QI9 Qdr QeW Qhu Qg5 QcR Qan Qah Qai QQ QG QN QJ Qaf QY QbM QbC QaT Qau Qar Qay Qat Qab QU Qac QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qb2u Qb2t Qb2s Qag QFV QjH Qavb Qez QaW QT QJh.
Theorem Yhk1 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->YD7 en tx key ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YD7 last tx key.
Proof.
intros D start At Nib NB SB Extra U P((hp&old&fresh&Ptr&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds) &Ext&Apart)Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeku en last tx key _ Dom Byte _ S).
- exact(Yap(strlit "ts")Yrs(proj1 witness_ts_check) (after_block_read,en)Code(proj2 witness_ts_check)_ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(Yekz bs pl rows n bo arr tx log buf extra en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Block Tx Gr)as(b&len&Owner&Lo&End).
apply(YkD en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x/\w2n YG<=w2n x/\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q&I&_&Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydn en hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold Ybz;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit(proj2(proj2 Range))Nib(proj1 Range)(proj1(proj2 Range))U P Run Cut).
Qed.
Import Qb2p QaD QaY QiT.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem Yhk2 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->query_owned extra key ->Ya s(strlit "addr")key ->(YD7 s tx key \/exists h,aligned 3 key/\w2n h<=w2n key/\Yekj s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YD7 t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp&old&fresh&_&_&_&_&_&_&Ts&_) &_).
destruct(YaE(Yd5 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
assert(Su:YD7 u tx key).
{ destruct Initial as[Marked|(h&Al&Low&Rows)].
- exact(Yekv s u tx key Ms A Marked Mark).
- exact(Yeks s u tx key h Ms A Al(proj1 Q)Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu&Cu&_).
assert(Au:Ya u(strlit "addr")key)by(unfold Ya;rewrite(Yh8 _ _ _ _ Mark);exact A).
assert(Here:reached optional s(YnA optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark Ms)as Mu.
destruct(Yd2x _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- change(YD7(Yl t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
assert(Sm:YD7 m tx key)by(change(YD7(Yl m)tx key);rewrite Frame;exact Su).
assert(Lm:YcH bs pl rows n bo arr tx log buf extra m)by(change(YcH bs pl rows n bo arr tx log buf extra(Yl m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(Yekv m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz&Cz&_).
assert(Az:Ya z(strlit "addr")key)by(unfold Ya;rewrite(Yh8 _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqj _ _ _ _ key v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+change(YD7(Yl t)tx key);rewrite Final,Same;exact Sz.
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
assert(Le:YcH bs pl rows n bo arr tx log buf extra en)by(change(YcH bs pl rows n bo arr tx log buf extra(Yl en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:YD7 en tx key)by(change(YD7(Yl en)tx key);rewrite Entry;exact Sz).
pose proof(Yel0 bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf&_).
assert(Lb:YcH bs pl rows n bo arr tx log buf extra before)by(change(YcH bs pl rows n bo arr tx log buf extra(Yl before));rewrite Exit;exact Lf).
assert(Sb:YD7 before tx key)by(change(YD7(Yl before)tx key);rewrite Exit;exact Sf).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(YD7(Yl t)tx key);rewrite Final,Last.
refine(Yhk1 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v D(reached_trans _ _ _ _ _ _ At Visit)_ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yeen Visit));exact Nib.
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
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ QbM QaT Qau Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QJh Qwl Qte Qfn Qbs Qaw QT QhD QaD QbB.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcFI Qb2u Qb2t Qb2s Qb2p.
Theorem Yhk3 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr -> (YD7 s tx addr \/exists h,aligned 3 addr/\w2n h<=w2n addr/\Yekj s tx h) ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YD7 t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcH(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwG in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(Yhk2 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
change(YD7(Yl t)tx addr);rewrite Result.
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Sz].
assert(E:reached QG.entry_call start YgK b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yab _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
refine(Yeku b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(Yekz bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x CellX hp old fresh Ptr Block Tx Gr)as(base&len&Owner&Lo&EndX).
destruct Owner as[(-> & ->)|[Ereg|(q&I&_&Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(Ydn b hp q base len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia.
Qed.
Theorem Yhk4 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr h rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->aligned 3 addr ->w2n h<=w2n addr ->Yekj s tx h ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YD7 t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(Yhk3 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QTL.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69 Q0c Qfn Q9o QSt Qbw QjN QaW.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match YekL with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye7y:YekL=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yeko:prefix_target(Yfu "acct")[strlit "sender"]check=Some YekL/\ arithmetic_prefix(Yfu "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2p Qb2s QcFJ.
Theorem Yhk5 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yekj s tx h ->query_owned regions key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\ Ya next(strlit "sender")key/\YD7 next tx key/\ YcH bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yeko as(Prefix&Pure).
destruct(Yg9 _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykm _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9a _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YekM input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye7y in Sub,Seen.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yekj en tx h).
{ apply(Yekk s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhk4 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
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
Import QH9 QI9 Qdr QeW Qan Qai QG QN QJ Qaf QY QaT Qau Qay Qat Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q5N Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 QIY.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb32 QcEx QcEz QVl QcEv QcF0 QcFH QcFK Qb2s Qb2p.
Theorem Yhk6 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 p ->caller_path YeU Yee e Yf1 p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yekj p tx h ->YcH bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->exists bound,child_run Yf1 p Ytz bound/\caller_path YeU Yee e Ytz bound/\ Ya bound(strlit "sender")key/\YD7 bound tx key/\ YcH bs pl rows n bo arr tx log buf regions bound/\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->Yif tx storage p ->Yif tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
destruct(YRf YeU Yee e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")YaeQ Ytz eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb32.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb32.YelE p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(Yhk5 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P(reached_trans _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce)as(next&last&Visit&End&Final&Send&Sm&Lm&Cm).
pose proof Empty as(_&Htx&_).
destruct(Yhk0 input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Sm)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(YD7(Yl z)tx key);rewrite Final;exact Sz|].
split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku Q8x Q8y QHG QiG Q0d Q8a Q5N QUL Q69 Q9o Qbw.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 QIY Qb32 Qxv.
Local Abbreviation mark:=(Yfu "acct").
Definition second_account_site:=match first_before mark YeU Ytz with Some q=>q|None=>Skip end.
Import Qb35 Qb34 QVl Qdg QcEv QcFJ Qb2t Qb2s.
Theorem Yhk7 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Ytz p ->caller_path YeU Yee e Ytz p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcH bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YD7 p tx key ->exists bound,reached Ytz p Yqb bound/\ caller_path YeU Yee e Yqb bound/\ Ya bound(strlit "sender")key/\YcH bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\YD7 bound tx key/\ (forall storage,w2n tx+72<=w2n storage ->Yif tx storage p ->Yif tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
destruct ProofBatch0076.Qb35.shape_checks as(First&Pure&Slots&Shape).
destruct(YwO mark YeU _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9a _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRf YeU Yee e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqb eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFp input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(MarkEn:YD7 en tx key).
{ change(YD7 s tx key);refine(Yeku p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(Yhk3 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name(or_introl MarkEn)Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:Yif tx storage en).
{ change(Yif tx storage s);unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QcFM.
Module QcFN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QN QJ QbM QbC QaT Qau Qar Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import Qp8 Qbb QI9.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 Qb2u Qb2t Qb2v QTL Qb2w Qb2x.
Lemma Yhk8 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:YcH bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall x,w2n bs<=w2n x ->memory t x=memory s x) ->Yel9 live s tx key ->Yel9 live t tx key.
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=Ynn(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply Yegr;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,Yekx bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydn s hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold Ybz;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
destruct live.
- exact(Yel7 bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(Yeku s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(Yekz bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End QcFN.
Module QcFO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QQ QN QJ QbA QaT Qau Qar Qat Qaa QZ Qab QU QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import Qp8 Qbb QI9.
Import panLang.
Import QT Qct.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 Qb2u QatF QdG QeU QaMa Qb2v QaMc QoE.
Lemma Yhk9 {F}(s:state 64 F)hp item ks ns key(extra:word 64->N->Prop):YaC s hp item ->Yav item=20 ->table_stride item=24 ->Yau extra item ->query_owned extra key ->Ye7F s(Yq item)ks(n2w 24)ns(n2w 1)key -> ~Ye7E(Yq item)ks(n2w 24)ns(n2w 1)key(YbZ ns(n2w 1)(n2w 8)).
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&Shape)Size Str Apart[Fit Query]V.
set(a:=table_arrays_at item)in*;set(cap:=Yc9 a)in*.
assert(Ix:1<=cap)by(unfold cap,Yc9;lia).
assert(L:exists pos,YdT s(Yq item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (Lo&Room&Lim) &KL&KN&_&_&_&_& [_ K] & [_ N] &_).
destruct V as(_&_& [_ K'] & [_ N'] &_);rewrite K in K';injection K' as<-;rewrite N in N';injection N' as<-.
set(ns:=array_nodes a)in*.
assert(At8:w2n(YbZ ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(Yr4 ns(n2w 1)(n2w 8)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off&Off&Header)|[Tag|(j&J& [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,Yo in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(Yr4 ns(n2w 1)(n2w 24)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(Ybln(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia)Ix ltac:(pose proof(w2n_lt ns);lia))as(_&Words).
assert(Q:YcJ(array_keys a+n2w 1*n2w 24)%w 20(YbZ ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold YcMf;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:YcJ key 20(YbZ ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b&len&R&Low&High).
assert(Seg:YV item ns((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold YU in Apart;lia.
Qed.
Theorem YhkA {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra tab key value ret:YcH bs pl rows count bo arr tx log buf extra s ->Y6o s tx key ->Yj s tx 16=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y6o t tx key.
Proof.
intros Group((Ts&r&rk&rn&Read&View&Lane) &o&ok&onode&Over&Ov)Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as<-.
pose proof Group as((hp&old&fresh&Ptr&A&Limit&BsFit&TxFit&Bs&Ts' &Block&Tx&Unique&Gr&Range) &Ext&Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(Ybo s tx _ fresh row Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yj s tx 16=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~Ye7E tab ok(n2w 24)onode(n2w 1)key(YbZ onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(Yhk9 s hp item ok onode key extra(proj1(proj1 Gr item I))Size Str(Apart hp old fresh Ptr Block Tx Gr item I)Q Ov). }
destruct(Yel3 bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run r rk rn Read View)as(Keep&Header).
set(accept:=fun(base idx:word 64)=>base=onode/\idx=n2w 1).
destruct(YcMl s t tab key(Word value)ret accept M T K V(Ye7G s tab ok(n2w 24)onode(n2w 1)key accept Ov(conj eq_refl eq_refl))Run)as(G&base&idx& (-> & ->) &Value&Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(Ye7H s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(Ye7H s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End QcFO.
Module QcFP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq Qa0 Qae Qaa QZ.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QcEm QkQ QI9 QT QeW Qab QJ QU Qay QaT Qac Qb2v QcFO Qb2w Qb2t Qb2u Qb2s QTL.
Theorem YhkB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YD7 s tx key \/Y6o s tx key) ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y6o t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit&Cover).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0e(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=Ynn(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply Yegr;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,Yekx bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(Yel8 bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia)Above x Geo);apply Write;assumption. }
change(Y6o(Yl t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(Yel4 bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
refine(Yeku s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(Yekz bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Ticket R O Vw x X).
- refine(YhkA en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
exact(Yel7 bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia)Ticket G Dom Byte PeerKeep Present).
Qed.
End QcFP.
Module QcFQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq QbA Qa0.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QI9 QT QeW Qab QJ Qay QaT QDu Qa0 Qaz.
Import extra.
Import QcFP Qb2v Qb2s.
Theorem YhkC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YD7 s tx key \/Y6o s tx key) ->query_owned extra key ->evaluate(YE3 TransactionWrite expr out,s)=(None,t) ->Y6o t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YE4 TransactionWrite)=Some(ValWord tab))by(exact(YDb s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
exact(YhkB en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End QcFQ.
Module QcFR.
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
Import Qoq QU Qfj Qa7 QaT Qbk Qca.
Import alignment.
Import QT QQ Qha QU Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qez QbPO Qax QSj QDu Qaav Qbf QbB QhD QaY QaD QbPw.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,Yl t=Yl s ->Pre s ->Pre t.
Hypothesis Data:Yd2o P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YE3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YE3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:Yl t=Yl s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma YhkD s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAn(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd2u s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YaE(YE3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Yj6 _ _ _ _ End))(First en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem YhkE s t val ret:mapped s ->Pre s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaE(YAn(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(YhkD s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Yj6 _ _ _ _ End)).
destruct(Yq3 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd2t b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0091.QbPw.Yg1L P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QcFR.
Module QcFS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qat QEx QaE Qiq QbA Qa0 QZ.
Open Scope N_scope.
Import Qau Qa7 QeW Qdr QQ.
Import Parameters.
Import QH9.
Import Ast.
Import QI9 QT QeW Qab QJ QU Qay QaT QDu QaD Qa0.
Import extra.
Import QcEp Q8a Q2g Qdg Qaav Qaj Qaar QSj QaD QcE QhD QcEq QcFQ QcFR Qb2w Qb2v Qb2s QTL.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcH bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv:= (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage(F:=F)).
Local Abbreviation status s:= (YD7 s tx key \/Y6o s tx key).
Theorem YhkF(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Y6o t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u/\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\ inv v/\Y6o v tx key).
assert(PreFrame:forall u v,Yl v=Yl u ->Pre u ->Pre v).
{ intros u v Frame[I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(Yl v));rewrite Frame;exact S. }
assert(Data:Yd2o Post).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u/\Y6o u tx key).
{ intros u(v&Mv&D&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,Yej,Yj;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_) &Ext&_).
refine(Yel7 bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia)_ ltac:(rewrite Gl;reflexivity)Dom Byte _ W).
- apply Yegr;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->evaluate(YE3 TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu((Lu&Cu&J&Cap&Sl&Rt) &S)A V Write.
pose proof(YhkC u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
exists v;split;[exact(YI _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,Yej;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(YhkE Pre Post key PreFrame Data _ _ Write s t val ret M(conj Inv Status)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I&Present).
exact(Write u v e1 e2 value Mu(conj I(or_intror Present))A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Align&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y29 u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRh u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);exact(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Theorem YhkG(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxB,s)=(Some(panSem.Return ret),t) ->Y6o t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAn(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd2u s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(Yl en));rewrite Entry;exact Status).
pose proof(YhkF en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv)StatE A V Body)as Present.
pose proof(eq_trans(Yj6 _ _ _ _ End)Exit)as Last.
change(Y6o(Yl t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End QcFS.
Module QcFT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJh Qbj QT.
Import QaN Qwl ProtectedGlobal Qak QD1.
Import QHG QiG Qfn Q9o Qbw.
Import extra.
Import SiteTracker QbJ Qb7.
Import QbXT Qaar QbXU Qxv Qbs QVl Qb34 QcEk Qb2X QcFJ Qb2v Qb2x.
Theorem YhkH input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrA balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->regions key 24 ->aligned 3 key ->Yel9 live s tx key ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(YrA balance)s YxB mid/\ evaluate(YxB,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\ YcH bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ Yel9 live mid tx key/\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yif tx storage s ->Yif tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrA balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(PhaseZ:Yel9 live z tx key).
{ destruct live.
- pose proof Layout as((hp&os&fs&Ptr&A&Hi&_) &_).
destruct(Yejq en z value key hp(fun _=>True) (path_mapped _ _ _ _ Ms Enter)Name Ptr A Hi(Yel2 en tx key(fun _=>True)Phase)Get)as(_&Words&_).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
pose proof Layout as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
apply(YelA en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence)Dom Byte(fun x Top=>Words x Logic.I Top)Phase).
- exact(Yhk3 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name(or_introl Phase)Get ltac:(lia)). }
assert(Amount:YgNW b balance).
{ intros Bal x X;apply(YgNZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhjb _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y1N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+exact(YelA b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity)Dm Be Old PhaseZ).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YekW bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcFT.
Module QcFU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW QcR Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Q69.
Import extra.
Import SiteTracker QbJ Qb7.
Import QbXT Qbs QVl QbXt QtZ QcFS Qb2x Qb2v Qb2s QcFT.
Theorem YhkI input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price(YrA balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yif tx storage s ->regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->Yel9 live s tx key ->evaluate(YrA balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y6o t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhkH input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&PhaseM&A& (copied&V) &Root).
destruct(YYC start price lower bo M(Yab _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yv0 input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:YD7 mid tx key \/Y6o mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(YhkG bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Own AlignKey KeyLow Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))Status A V Commit)as Present.
change(Y6o(Yl t)tx key);rewrite Exit;exact Present.
Qed.
End QcFU.
Module QcFV.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku QHG QiG Q8a Q5N QUL Qbp Q69 QaW.
Import extra.
Import Qbf QaXj QdL SiteTracker QxA QeP Qih QbJ Qb7.
Import Qb31 Qb2l QIY Qbs QbXt Qdg QcEr Qb35 QRU Qt9 Qex QcT QVl Qb30 QcEs QSj Qb2x QcFN QcFU Qb2s.
Definition YhkJ(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition YhkK:=Seq(YAn(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip Yee).
Local Abbreviation cut:= (before_mark YhkJ Yqb).
Local Definition allowed f:=bool_decide(f=strlit "increment_nonce") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Example balance_cut:first_before YhkJ YeU Yqb=Some YhkK/\ spine_slot YhkJ(strlit "sender")Yqb=true/\ checked_frame_control YQf allowed cut=true/\(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true/\ allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhkL input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YhkJ YhkK e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YD7 s tx key ->inv e/\exists live,Yel9 live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,Yel9 live v tx key).
assert(Own:regions key 24)by(right;auto).
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAr _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAq _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYC start price lower bo M(Yab _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|destruct Wu as(live&Phase);exists live;change(Yel9 live(Yl v)tx key);rewrite Fr;exact Phase]. split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yif tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlG cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeS cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6X YhkJ Yqb s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yda _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(Yf0 _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjk _ _ _ _ _(proj1(proj2(proj2(proj2 balance_cut))))At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Inner Bo(proj1(Names _ _ Inner))SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live&Phase);exists true.
refine(YhkI input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+apply bool_decide_spec in N;exact(Edit N).
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ysu,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split.
2:{ destruct Wu as(live&W);exists live.
pose proof L as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
exact(Yhk8 en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)ltac:(rewrite Ts,Tz;reflexivity)Dom Byte High W). }
exact(conj Lz(conj Cz(YekW bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb2 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split.
2:{ destruct Wu as(live&W);exists live;pose proof L as((hp&os&fs&Hp&_) &_).
refine(YelA en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity)Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold Yif,Yej,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y0Q _ s pair(proj1 Ms)YQf allowed Calls _ _(proj1(proj2(proj2 balance_cut)))s last _(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init(ex_intro _ false StartW)))).
intros p Sp;apply YdrC;exact(YcqY cut s pair p Sp).
Qed.
End QcFV.
Module QcFW.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qat Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku QHG QiG Q5N QUL Q69.
Import extra.
Import SiteTracker QbJ Qb7.
Import Qb2l QIY Qbs QbXt Qb35 QRU Qt9 QVl QbXT QcEs QSj QcFU Qb2v Qb2s QcFV Qaz Qdk.
Local Abbreviation YahS:= (YAn(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma YhkM {F}(s e:state 64 F):caller_path YeU Yee e YhkK s ->exists z,evaluate(YahS,s)=(None,z) /\Yl z=Yl e/\clock z=clock e.
Proof.
intros Path;destruct(YAr _ _ _ _ _ Path)as(z&Run&Fr).
destruct(YAq _ _ _ _ _ Path)as(z' &Run' &E);rewrite Run in Run';injection Run' as<-.
change(evaluate(Seq YahS(Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YahS,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exists last;auto.
Qed.
Theorem YhkN input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yif tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 price ->reached Yf1 price Yqb s ->caller_path YeU Yee e Yqb s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YD7 s tx key ->Y6o e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(YwO YhkJ YeU _ _ _ _ _ Path(proj1 balance_cut))as(u&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(YhkL input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Head ltac:(lia)Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)as((L&Scan&Empty) &live&Phase).
destruct(YhkM u e Tail)as(z&Call&Frame&Cl).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&val&fin&Args&Look&Body&_&Exit).
assert(Entry:QJ.entry_call u(strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")]pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Head(proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key(proj1 Mu)eq_refl Su Entry)as(-> &Name).
set(en:=set_locals ls(dec_clock u))in*.
assert(Esite:reached Yf1 price(YrA true)en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(YYC start price lower bo M(Yab _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Visit);lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(YhkI input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Esite Bo(proj1(Names _ _ Esite))ltac:(intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty(or_intror(conj eq_refl eq_refl))AlignKey KeyLo Phase Body Cf)as Present.
change(Y6o(Yl e)tx key);rewrite<-Frame,Exit;exact Present.
Qed.
End QcFW.
Module QcFX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QJ QY QaT Qau Qat Qck QZ Qab Qac QcQ QaP.
Import panLang.
Import QT QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qku QHG QiG Qpl QoJ Q5N.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qgs Qbg QaV QXx QcEj QVl QRv QHG QcF6.
Import QcEv Qd2 QgC Qp8 QG QJ QT QQ Qac QY Qah Qai Qak QbX Qc0 Qcb QoJ QZ Qab Qol QiG Qck Qat QeW QaN.
Import Parameters.
Import Qcb QeW Qc0 Qck Qat Qak QG QT QJ QQ Qac QY Qai Qol QHG QcFF.
Open Scope N_scope.
  Theorem YhkO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcH bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage e/\ (Yh6 start pl ->Ybc start pl ->YTq pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_&Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.
Theorem YhkP input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcH bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\Yif tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(YhkO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.
Theorem YhkQ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) -> (forall off,List.In off[48;56] ->Yj e pl off=Yj pre pl off) -> (forall off,List.In off[56;64] ->Yj e bo off=Yj pre bo off) ->Ylp bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(YhkP input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(FromPre:reached Yag pre(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(Yfu "price")YeU(Ydm false)=Some Yf1)by(vm_compute;reflexivity).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(YoU input ctxt s0 k out Yee e D Ro(reached_trans _ _ _ _ _ _ Site(cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output&Prior).
assert(Each:forall c,cells c ->YJ1 e bo arr(n2w 0) /\YbR e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Lo&Hi&Fl&_&_&_&L&Scan&_).
exact(Yhjl pre e Yee bs pl rows n bo arr tx log buf c dir floor(path_mapped _ _ _ _ M Root)AtE Sk Output(Prior c InC)J B Al Lo Hi Fl(proj1 L)Scan PlCells BoCells). }
destruct Cells as(c&C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.
Theorem YhkR input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Yh6 start pl ->Ybc start pl ->Ylp bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c&InC).
destruct(YhkO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&_&_&_&_&_&_&_&_&_&_&_&_&Words).
destruct(Words Digit Nib)as(Pl&Bo).
exact(YhkQ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End QcFX.
Module QcFY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qat Qck QZ Qab QU QcQ QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qku QHG QiG Qpl Q5N.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qb35 Qgs Qbg QaV QXx QcEj Q8z Qag QeB Qa8 QRv QHG Qp8 QbXt Qb2p QcFL QcFM Qb2s QcFW Qb2v QcEs QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbX Qc0 Qcb QZ Qab Qol QiG Qck Qat QeW QaN.
Import Parameters.
Import Qcb QeW Qc0 Qck Qat Qak QG QN QT QJ Qaf QQ QY Qai Qol QHG QcFF QcFE.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem YhkS input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->Ylp bo arr pl rows n bs cells pre ->Yj m bo 24=Yj first bo 24 -> (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists out p q tx log buf dir floor key,let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in reached QG.entry_call start Yas out/\reached Yas out Yf1 p/\ reached Yf1 p Yqb q/\caller_path YeU Yee e Yqb q/\ aligned 3 key/\w2n tx+72<=w2n key/\Ya q(strlit "sender")key/\ YcH bs pl rows n bo arr tx log buf regions q/\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor/\ YD7 q tx key/\Y6o e tx key/\ YcH bs pl rows n bo arr tx log buf regions e/\w2n YG<=w2n bs/\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1g start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUe start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfu "price")YeU(Ydm false)=Some Yf1)by(vm_compute;reflexivity).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yekn input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhk6 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(Yhk7 input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Mb)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
pose proof(reached_child _ _ _ _ _ _(reached_root Yf1 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact Journal. }
destruct(YYC start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf1 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5(split;[assumption|]);split;[lia|];do 4(split;[assumption|]).
split;[exact(YhkN input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq))Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order(conj Lq(conj Cq Eq)))).
Qed.
End QcFY.
Module QcFZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QRL Q5M Qvc QhN Qck Qat QeW Qcb Qan Qae QJ QbW QT QQ Qlf QGU.
Open Scope N_scope.
  Theorem YhkT {F}(e site:state 64 F)bo arr pl rows n bs ws tx log buf dir floor fence(msg first:word 64):mapped e ->Yelw e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yn e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YNR site msg fence first ->Ya2 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ygy site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me((eh&top&He&Ht&Span) &ToSite&Dom&Byte&Globals)Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as<-.
destruct WT as(h&warm&Ptr&Al&_).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as<-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k[<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In Yha];tauto. }
split.
- exact(Yd2z e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep).
- apply(Yego e site bs pl rows n bo arr tx log buf ws dir floor eh h(w2n eh)Me Group(YeD4 e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))Bs ltac:(lia)He Ht Al Span Dom Byte Keep Names).
Qed.
End QcFZ.
Module QcFa.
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
Import QG QJ QQ QaX QU QN QT Qad Qac QY QaJ Qol Qan QIY Qb2O Qb2X Qb2W Qlf Qb2M Qae Qb2g Q6k Qb16 Qku QiG Qbj Qa4 Qb1L QD1 QRv QaN Qb2N Qai Qb2h Qlj QA1 Qb2i Qb36 Qyj Qag QGU Qb3K Qb3J QRL QbKz QhX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells(watch:state 64 F->word 64->Prop):let inv:=Ylp bo arr pl rows n bs cells(F:=F)in(forall e h,caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->inv e ->Yn e h ->forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydm false)mid ->lower<=clock site ->caller_path YnH YcO site(Ydm false)mid -> (exists c,cells c) ->w2n YG<=w2n pl ->w2n bs<=w2n bo -> (forall e,caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->inv e/\YejT e bs(w2n YG)) -> (forall e a mv,caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->(forall h,Yn e h ->w2n h<=w2n mv) ->warming_key_count a/\warming_row_inputs a) -> (forall e a u mv,caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->Yn a mv ->(forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\Yejl u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->Yejl u key(fun y=>y=x)) -> (forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)mid/\lower<=clock e/\ Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(YwO Yl4 YnH _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YwO YeU Yl4 _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yay _ _ _ _ Ras)as Ta;pose proof(Yay _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie&Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(YejZ start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeXr start mid lower M B U P Mid ltac:(pose proof(Yay _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm e a mv ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit Order)as((k&Nk&Bound) &Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(YejC mid a h mv(n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(YbxC start e Yee M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n mv)by(intros x W;pose proof(WordRange e eh ToE ltac:(lia)Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(YbW site mv 152/\YbW site mv 160) /\Ya site(strlit "m")mv/\YNR site mv mv first/\ (forall valid,(forall sn s1 tab,reached Ykh a Yuk sn ->child_run Yuk sn YMb s1 ->Yn sn tab ->Yej2 s1 mv valid) ->Yej3 site mv valid) /\Yej4 a site mv/\Yej5 a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site(watch e)WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists Yc2,Yc1;exact Lay)KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA&TX);split;[|exact(conj KA TX)].
destruct(YekD start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L&R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia)EtoA ToA Ha Order R Sender Keep)as(key&Name&Pair&Words).
split;[exact(Yejr a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name Pair)|].
intros x W;exact(Yejs u key(clock site)x(path_mapped _ _ _ _ Ma R)Name(Words x W)).
- exact After. }
destruct Fr as((first&Links&Named&Tables&Target&Header&Older) &Fr&Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(YejS start e a eh bo arr pl rows n bs cells Yc2 Yc1 M AtE EtoA He Le Cells Ie);[|exact(YejY start e M B AtE)].
intros d x D Read;exact(YejV e eh bs pl rows n bo arr d _ He(proj2 Ie d D)Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold Ya in Named,Hm0;rewrite Named in Hm0;injection Hm0 as<-;exact Links|].
split;[exact(YedW bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras)Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(YEL bo arr pl rows n bs cells e eh a Ma(reached_byte_order _ _ _ _ Rea)Fa)as(_&_&_&_&K1).
destruct(YEL bo arr pl rows n bs cells a mv site Ms(reached_byte_order _ _ _ _ Ras)Fr)as(_&_& (top&Ht&Low&High) &_&K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key[->|In].
+exact(proj2(Yaj _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me) (proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top&warm&Ptr&Al&Lim&Room&Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older(Yelk start a site mv(proj1 M)Ma Ha Limit AtA Header)))))))))].
apply(Target(Yels e));intros sn s1 tab Q Edge Tab.
exact(proj2(Yelt start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia)Ie He x W)as(Floor&BoundX);exact(YekJ e a eh _ _ x Me He Le(YejY start e M B AtE)EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c&C).
apply(YekE a site mv bs pl rows n bo arr c cells Ma(path_mapped _ _ _ _ Ma Ras) (reached_byte_order _ _ _ _ Ras)Ha C(proj2 Ia c C));[|exact Fr].
apply(YekE e a eh bs pl rows n bo arr c cells Me Ma(reached_byte_order _ _ _ _ Rea)He C(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End QcFa.
Module QcFb.
Import Qv4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QRP Qdr Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qaa QZ Qab QU Qad Qac QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl QUL.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx Qag QeB Qa8 Qb2l QcF7 Qw9 QHG QAM QAy Qb2 Qlj QRL Qlf Qb2W Qb2X Qb36 Qb2v QcF8 Qb3K QHf Qew QcF9 Qpb QcFA QcFB QmW QcFD QOj QaQ Qdr Qan QaT Qau Qaa QcQ QaP.
Import Qp8 QUL QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak QbX Qc0 Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import Qb2v QcFF QRL Qat Qcb Qan Qae QG QJ Qa4 QY QaJ Qai QU QN QT QQ Qah Qaf Qac Qew QRP QIY Qlf Qb3K Qad Qv4 QmW QZ QOj QHf QcFX QcFY QcFZ QcFa QhX.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall pre m site,reached QG.entry_call start Yag pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Ypz pre bs bo arr ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YnH YcO site(Ydm false)m ->lower<=clock site ->inv m ->YeXz bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\ inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\exists e,caller_path YeU Yee e(Ydm false)m/\ lower<=clock e/\Yelw e site/\Yj site bo 24=Yj e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YuI e bs prop ->YuI site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (Yhjr e bs pl rows n bo arr protected/\YU7 e/\Yg38 e bs) ->Yhjt e lower ->forall c,cells c ->YOR start site bo arr pl rows n bs c protected).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YzT input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(YnR input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yei2 start pre m lower bs pl rows n bo arr c M(Yab _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yejl u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhkS input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YelH start e a u bs pl rows n bo arr tx log buf key mv _ M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yel2 u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\lower<=clock e/\ inv e/\Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhjn e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yag pre YcO site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YJ _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)LocalSite));exact J.
+split.
*rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ PreCode(eq_refl:keeps_key Ybt YhK Yag=true)LocalSite));exact B.
*split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhkU&Named&WarmTables&Value&Origin).
pose proof(YhkT e site bo arr pl rows n bs d tx log buf dir floor fence msg YhkU(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor WarmTables)as(SiteGroup&Bounded).
pose proof(Yfn8 e site bs pl rows n bo arr tx log buf d dir floor fence(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor)as Registration.
assert(SenderRegion:YNx site bs tx msg fence YhkU).
{ pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhjx e site bs pl rows n bo arr tx log buf msg fence YhkU _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yha];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
exists key;eexists;exact(conj SenderCell(conj Query(YAe site bs tx msg fence YhkU _ Owned))). }
pose proof Origin as(a0&_&_&_&_&_&_&_&_&gas&bank&available&RegWord&BankWord&Free&Sum&Cap).
pose proof(Yg39 e site msg bs Value InBlock)as Range.
assert(EmptyEnv:Yj site msg 24=Word(n2w 0) ->Yht site msg fence).
{ intro Zero;apply(Yhju e site msg YhkU fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(Yejs u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ YhkU(conj Named(conj WarmTables(conj(ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0&os&fs&Hp0&_&_&BT&TxEnd&_).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as<-.
pose proof Data as(_&_&Dom&Byte&Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(YemL e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=Yhjq e site bs pl rows n bo arr tx log buf h0 protected Group(GapE tx log buf Group)Hp0 LoProtected HiProtected ltac:(lia)Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In Yha];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhkR input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\ lower<=clock e/\ Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yab _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhjm e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yelu start e a sn s1 mv tab M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcFb.
