From Candidate Require Import ProofBatch0117 ProofBatch0086 ProofBatch0076 ProofBatch0135 ProofBatch0077 ProofBatch0025 ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0028 ProofBatch0074 ProofBatch0003 ProofBatch0024 ProofBatch0002 ProofBatch0035 ProofBatch0039 ProofBatch0088 ProofBatch0080 ProofBatch0085 ProofBatch0089 ProofBatch0093 ProofBatch0090 ProofBatch0130 ProofBatch0128 ProofBatch0095 ProofBatch0052 ProofBatch0023 ProofBatch0118 ProofBatch0001 ProofBatch0065 ProofBatch0075 ProofBatch0046 ProofBatch0059 ProofBatch0020 ProofBatch0029 ProofBatch0021 ProofBatch0036 ProofBatch0045 ProofBatch0116 ProofBatch0063 ProofBatch0079 ProofBatch0019 ProofBatch0087 ProofBatch0084 ProofBatch0078 ProofBatch0032 ProofBatch0064 ProofBatch0082 ProofBatch0101 ProofBatch0062 ProofBatch0037 ProofBatch0018 ProofBatch0125 ProofBatch0132 ProofBatch0073 ProofBatch0071 ProofBatch0134 ProofBatch0058 ProofBatch0066 ProofBatch0026 ProofBatch0056 ProofBatch0014 ProofBatch0041 ProofBatch0010 ProofBatch0092 ProofBatch0004 ProofBatch0061 ProofBatch0072 ProofBatch0022 ProofBatch0124 ProofBatch0129 ProofBatch0122 ProofBatch0104 ProofBatch0091 ProofBatch0081 ProofBatch0123 ProofBatch0120 ProofBatch0126 ProofBatch0127 ProofBatch0131 ProofBatch0114 ProofBatch0133 ProofBatch0083 ProofBatch0119 ProofBatch0103 ProofBatch0005 ProofBatch0121 ProofBatch0094 ProofBatch0100 ProofBatch0102 ProofBatch0060 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0105 ProofBatch0043 ProofBatch0098 ProofBatch0009 ProofBatch0042 ProofBatch0115 ProofBatch0038.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
Module QckB.
Import Q7O QcEP QHr QcEO Q6w QcDy Qcjn QvW Qcjo.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB QcB Qab Q6w QIq QHR Qd6 QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qb3 QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qfr Qg8 QaC Qat Qae QfQ QbU Qas Qaa QZ QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU Qae.
Import QEP QGy Qcas Qa8 Qad QSX Qa0 Qcjq QTe Qj5 Q5A Qao Qaa Qnl Qd6 Qcau QfQ Qb3 Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Definition commit_layout(s:S):=Lay s/\Scan s owns/\YiY s written second/\ forall a,(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a ->memory s a=memory head a.
Theorem Yitv(s t:S)row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->Yemm s row dst ->Yl s tx(record_offset row)=Word dst ->Yca(record_key_size row)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->commit_layout s ->commit_layout t/\ ((record_offset row=16 \/record_offset row=48) ->Yc7 s tx ->Yc7 t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot(Fit&Cover)T K V Run(L& (Sc&Ix) &Tb&Wt).
pose proof(YiT s bs tx msg fence first owns owns(proj1 Sc) (proj1 Sc))as Full.
destruct(YhjY s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt&St&New&Stable&High&Warm0&_&Exp).
split.
2:{ intros Offs Rows.
refine(Yhja s t bs tx msg fence first owns row dst key value ret(proj1 Sc)Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold Yl;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&Fp&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,Yn s h ->Ybi s h r ->Yl s msg 152=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a)by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(Yhio t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YC;rewrite Yo by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply YkX|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(Yy4 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yl s msg 152=Word(Yq r))in Sl.
assert(E:tab=Yq r).
{ unfold Yl in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yq r)88)by(left;auto).
pose proof(YQ5 s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YC;rewrite Yo by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End QckB.
Module QckC.
Import QckB QcES QcER QcDk Qlt QcDL Qit QHr Qcjn Qcjo.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QQ QN QT QJ QaP Qb2 QaE Qit QdB QcB Qab QIq QHR QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QQ QJ QqP QaH Qfv Qj5 QcF Qfr Qg8 QaC Qae QbU Qas Qaa QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qad QSX Qcjq QTe Qj5 Q5A Qao Qaa Qcau Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem Yitw(s t:S) (next cnt:word 64):mapped s ->YH ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true -> (forall hp,Yn s hp ->w2n hp<=w2n next/\w2n next<=w2n Yy/\YSZ s t hp next log) ->L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow(Lay& (Sc&Ix) &Tb&Wt).
assert(JHi:w2n log+YP<=w2n tx)by lia.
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
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YP<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
destruct(Yhjg s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log YP Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>Yhjh s bs tx msg fence first hp log YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[exact Lt|split;[exact(conj(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+YP<=w2n a)by(intros ax Wax;lia).
exact(Yvt s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(Yvh s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA&_)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Inside;apply Band;lia.
+subst a;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End QckC.
Module QckD.
Import QckA Qcau Q7O QcEP Qkf QckC Qdv QbLe QckB QcDk QcDL Qit QcEO Qcjn QvW Qcjo.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ QaE Qit QdB QcB Qac Qab QIq QHR QkY Qd6 QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf Qb3 QwE Qyc Qdv QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf QaQ Qfr Qg8 QaC Qae QbU Qas Qaa QZ Qac QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae.
Import QEP QGy Qcas Qa8 Qad QSX Qa0 Qcjq QTe Qj5 Q5A Qao Qaa Qd6 Qcau Qb3 Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x/\Yc7 x tx).
Lemma code_48_set(s t:S)dst key val ret:mapped s ->(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yca 32 owns key ->Yl s tx 48=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls&Data) &Rs).
pose proof Ls as(LayS& (Sc&Ix) &_).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(YhjZ s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(Yitv start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt&NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Y7 s bs tx msg fence first R ->Y7 t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(YiT s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Yca 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&O&Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(YhjY s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_&_&New&_).
exact(Yd3 t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT&_) &_);destruct Lt as(_& ((_&Cat) &Sep) &_).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.
Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:mapped entry ->reached root entry jset s -> (forall b len,base b len ->owns b len) ->YH ev ->YbX bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->YbF s log ->Yca 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yl s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J&Cap)Q Tab K0 Value Slot Run((Init&Data) &Rows).
pose proof Geo as(Before&JB&BA&AT&FloorLo).
pose proof Init as(_& (R&_) &_).
pose proof(proj1 R)as(h&os&fs&ws0&H&_&Max&BL&TL&MF&Ff&Fh&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YEH root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yl en tx 48=Word dst).
{ unfold Yl;rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yn s q ->w2n q<=w2n top/\w2n top<=w2n Yy/\YSZ s en q top log).
{ intros q Hq;rewrite(YvY _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(Yitw start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr ltac:(apply Base;left;apply YkX)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData&Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last&Rd).
split;[|change(Yc7(Yj t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YI _ _ _ _ Exec Me) (f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckD.
Module QckE.
Import QaT Qcjs Q3B QWk QhV Qcjh Qck5 Qa0.
Import QbJd SiteTracker QaU QbU.
Import Qck9 QckD QbEm QxB QcDR QpN QdK QaV Qdv QaC Qas QJ QU Qcjo Q7O Qcjn QvW Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qbs.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA call ->reached YcA call Yi7 hs ->Ya hs(strlit "authority")key ->Yca 20 owns key ->lreach Yi7 hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbX bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcA call(Yh guestFn_jset)x ->YbF x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Yc7 x tx ->(live R y/\Yc7 y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Yaa _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVM call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhi9 hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcN u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbD _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply YkX)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex Yjj en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End QckE.
Module QckF.
Import Q7O QcEH Qr7 QckC Qdv QbLe QckB QcDk QcDL Qit QHr Qcjn QvW Qcjo.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qb2 QaE Qit QdB QcB Q0i Qac Qab Q6w Qb4F QIq QHR QkY Qd6 QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX QwE Qyc Qdv QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qfr Qg8 QaC Qae QbU Qas Qaa QZ Qac QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae.
Import QEP QGy Qcas Q0i Qa8 Qad QSX Qa0 Qcjq QTe Qj5 Q5A Qao Qaa Qd6 Qcau Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Lemma Yitx s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yn t h)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yzi s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(Yvt s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
Qed.
Theorem Yity(entry s t:S)key rv:mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->YH ev ->YbX bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->YbF s log ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->L s ->L t/\(Yc7 s tx ->Yc7 t tx).
Proof.
intros M At Addr Q Base Fr(Before&JB&BA&AT&FloorLo)PB MT TW Ord Link(J&Cap) (Storage&hp&H&Account)Run Init.
pose proof Init as(_& (R&_) &_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(Yzs entry s tx(proj1 M)At Ts)as(dst&arg&val&_&Slot&Tab&Key&Value).
pose proof(YyN entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YEH commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(YepV s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte(fun a Hi=>Write a(or_introl Hi)))as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yl en tx i=Yl s tx i).
{ intros i Bound;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yl en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:Yemm en Ywz dst).
{ apply(Yemq en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yn s q ->w2n q<=w2n top/\w2n top<=w2n Yy/\YSZ s en q top log).
{ intros q Hq;rewrite(YvY _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(Yitw start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr ltac:(apply Base;left;apply YkX)Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(Yitv start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin Ywz dst key val v Me Fr Base PB ltac:(lia)Link Member ltac:(vm_compute;intuition discriminate)ltac:(unfold Ywz;cbn;lia)Strong Field Q T K V Exec Mid)as(Last&NextRows).
split.
2:{ intros Rs;change(Yc7(Yj t)tx);rewrite End.
apply(NextRows(or_introl eq_refl)).
refine(YhjP s en bs tx msg fence first owns log YP h top(proj1 R)Jown After ltac:(lia)Rs H Top(proj1 Span)Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(Yitx fin t ltac:(apply Base;left;right;auto)Ord(YI _ _ _ _ Exec Me) (f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckF.
Module QckG.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaE Qit QdB QcB Qab QIq QHR Qd6 QbU Qaa.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX QwE Qyc Qdv QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QEP Qcaq QGy Qfr Qg8 Qao.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI u msg).
Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start commit s ->lower<=clock t ->YbF s log ->mapped s ->Ya s(strlit "addr")key ->Yca 20 owns key -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbX bs tx log bo arr floor ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run((Sc&Ix) &Cache&Rows&Link& (src&From&Src) &dst&To&Dst)End.
assert(Reg:YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next&_&CT).
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct Names as(J&Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YC b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YC;destruct Cases as[->| ->];rewrite Yo by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfqd s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_&_&Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yl;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yl;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End QckG.
Module QckH.
Import Qcjs Qck5 Qcjh QHR QIq Q7O QckF QckG QNX Q0i Q5S QE7 Q1F QckC Qdv QbLe QckB QcDL Qit Qcjn Qcjo.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB QbC QcB QFk Q0i Qac Qab Qb4E QIq QHR Qww Qd6 QbU.
Import panLang.
Import Q5S QE7 Q1F Qaj Qbs.
Import QNX Qkf QwE Qyc Qdv QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf Qfr Qg8 QaC Qae QfQ QbU Qas QZ Qac QcB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae Qww QbC.
Import QEP QGy Qcas Q0i Qa8 QSX Qcat Qb4D Qcjq QTe Qj5 Q5A Qao Qd6 Qcau QfQ Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbF en log ->mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbX bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Yc7 en tx ->Yc7 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Yc7 en tx ->Yc7 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Yitx start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y15 en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(YnC en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbF u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(Yity start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzs en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(YyN en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Ywz dst key val value Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End QckH.
Module QckI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaM QaWV QQ Qac QeR Qab Qaf QJ Qbk Qae Qbs Qak QaA Qcs Qad QN QajA.
Import Parameters.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y8v:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YBt _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YDA a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YBt _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YDA a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Import Qa2 Qbw QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yitz {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->Yj en=Yj s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y8v in Run.
destruct(YSa _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y8v;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaE nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbC before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
destruct(YaE nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaE nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yp5 in End;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yak updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybf(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 5)nonce_copy(Check key In)before copied None(YJ _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem Yiu0 {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(Yitz s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QckI.
Module QckJ.
Import Qcjs QWk Qcjh Qcjr Q7O QcDb QWO Qbs QckI Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QJ QQ Qdu Qj5 Qr7 Qfr Qg8 Qad Qaa QU Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb0j.
Import QcX Qhx.
Import QEP Qcas Qcam Qao Qaa QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjq QHr QTe.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YCy ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(Yiu0 s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI y msg).
{ exact(YHA sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YmJ sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGx sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvt sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End QckJ.
Module QckK.
Import QcS9 QcdQ Qcy.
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
Import QZ QQ1 Qaa QaE Qw9 Qng QT4 QN Qau QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ QWO.
Import Qb8f QaL QbC QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikD e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->Yp6 e tx fence ->YeG tx log site/\Yp6 site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key(Links&OldJournal)St.
pose proof Group as(h&old&fresh&warm&Layout).
pose proof Layout as(Ptr&_&_&BT&TF&FM&MF&FH&B0&T0&Block&Tr&Warm&Gr&_).
pose proof(YmJ e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(YitZ e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YiMg e site bs tx msg fence first hp top old fresh warm owns Layout _ Last Grow(eq_trans Bs B0) (eq_trans Ts T0)D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r&b&len&I&Seg&Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeXg e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YDa e hp r b len T Seg)as(L&_&Upper).
destruct(YYw off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybq e tx _ _ spec Tr Tin)as(xs&q&ys&Eq& (Dom&Field) &_).
assert(Slot:Yao e tx(record_offset spec)(Yq r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya9 e hp hp q r Rq(proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QckK.
Module QckL.
Import QckK Qcjs Qa2 Qng Qag Qcjr Q7O QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU QcF.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QlD Qaa Qae Qad.
Import QpN SiteTracker QTe.
Import QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo.
Import Qcjl QcdQ QcDa QrE Qyk Qag QhU Qcf Qkf.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Yc7 entry tx ->cache_below entry written -> (live t/\Yc7 t tx) /\cache_below t written/\ (loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(YhiI head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(YhiG head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcO9 _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpY _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yvh entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbN journal_key _(YbK journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikF entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QckL.
Module QckM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7L QcB Qas Qhx QaT QJ Qaf QU QN QT QcF Qb3g QCx Qav Qb4C Qdu.
Open Scope N_scope.
Import QcDD QasR Qlo QqD Qcf Qcjs QcCw.
Local Opaque evaluate Yi guestAst.
Local Definition Yiu1:=match Yh guestFn_validate_authorization_checks with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:forallb(YaF Ye5N code_member)(functions guestAst)=true/\ excludes_site Ye5N code_member Yiu1=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yiu2 {F} root(s u:state 64 F)field key:Yhhl root ->code s=Yi ->Ya s(strlit "addr")key ->reached root s(Ylm field)u ->Ya u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(YaU _ _(proj1 deploy_reads_only)root s _ _ C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
refine(Yeny root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr _ u Visit _).
destruct field;first[reflexivity|discriminate Allowed].
Qed.
Local Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma Yiu3 {F}(s u:state 64 F)field key:code s=Yi ->Ya s(strlit "authority")key ->field<>transaction_code ->reached(Yh guestFn_validate_authorization_checks)s(Ylm field)u ->Ya u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]Yiu1)s(Ylm field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p&x&Step&Rest)];[discriminate Bad|].
pose proof(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct(Ydv s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)as(a& -> &V&K)end.
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(Yiu2 _ _ _ field key(or_intror(or_introl eq_refl))Cx K Rest).
- pose proof(YaU _ _(proj1 tail_only_code)_ _ _ _ Cx(proj2 tail_only_code)Rest)as E.
destruct field;first[discriminate E|contradiction].
Qed.
Definition Yiu4 f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".
Theorem Yiu5 {F}(s u:state 64 F)f field:YKw f=true ->List.In f loop_readers ->code s=Yi ->reached(bodyof f)s(Ylm field)u ->field<>transaction_code ->f<>strlit "get_code" /\forall key,Ya s(Yiu4 f)key ->Ya u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(Yiu3 s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(Yiu2(Yh guestFn_account_exists)s u field key(or_intror(or_intror(or_intror eq_refl)))C A Visit)].
- split;[discriminate|intros key A;exact(Yiu2(Yh guestFn_get_pre_state_account)s u field key(or_intror(or_intror(or_introl eq_refl)))C A Visit)].
- pose proof(YaU _ _(proj1 code_set_sites_checked)_ _ _ _ C(proj2 code_set_sites_checked)Visit)as E.
destruct field;first[discriminate E|contradiction].
Qed.
End QckM.
Module QckN.
Import QUN SiteTracker QpN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7L QcB Qas Qhx QaT QJ QN QT QcF Qdu.
Open Scope N_scope.
Import Qcjs.
Local Opaque evaluate Yi guestAst.
Import Qey.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")YgP=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")YgP=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End QckN.
Module QckO.
Import Qcjr Q7O QcDf Qcjn Qau Qah QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaU Qan Q7H QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy QcHH QQW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbN2 QbN3 QbMw QbJG QVs QHr QTe Qaa Qj5 Q5A QZ QWO Qlt Qa8.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child in live entry/\Yc7 entry tx ->live t/\Yc7 t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yitm input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YQX _ _ _ _ Re)(Yac _ _ _ D)).
pose proof(Yvh entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yq(auth_row written a0))with written in L;lia. }
destruct(YfjQ entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1y o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfuf entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(Yfui entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YhiM entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvt entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y5e child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(YmJ _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YV4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(YhpF t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End QckO.
Module QckP.
Import Qcjr Q7O Qcjo QcDd Qcjn QckO Qbj6 QbJH QbEw Q7H Qd6 QaQ Qau Qah QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac Qae Qan Q7H QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbN2 QbMw QbJG QVs QaQ QHr QTe Qj5 Q5A Qat QWO QbO Qa8.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child in live entry/\Yc7 entry tx ->exists key,Yn entry key/\rv=ValWord key/\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child owns(fun p len=>p=key/\len=24)t/\ Yc7 t tx/\Y7 t bs tx msg fence first(YkL owns key) /\ Yca 20(YkL owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final&RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&oldb&H&Al&Cap&Grp).
destruct(Yitm input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low&High&World).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YQX _ _ _ _ Re)(Yac _ _ _ D)).
pose proof(Yvh entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yq(auth_row written a0))with written in L;lia. }
destruct(YfjQ entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(Y1y(Some(panSem.Return rv))I))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfuf entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfWI entry t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YmJ _ top(Yab hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfWD start entry t rv M(Yac _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
assert(Ex:Yfor written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(Yfov written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(YmJ entry h hp Ph H)in Ready.
destruct(Ydo entry hp row b0 len Ready Seg)as(_&Le);unfold YU;right;exact Le. }
destruct(YhiK entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Ex Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&_).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(Ygpm entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End QckP.
Module QckQ.
Import Qcjs Qcju QcjW Qcjh QhV QaT Qcjr Q7O Qcjn Qcjo QbU QU Qaq QckO QbJH Qd6 QaQ Qau Qah QQ QcF Qao QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A QZ Qa8.
Import Q7C QckP QVG QbMx QaD QP1 QqD Qcjx QaC Qas QCx Qdp Qhx.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmK x ->QJ.entry_call x(strlit "recover_authority")[Yts]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child in(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Yc7 x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YkL owns key)written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Yc7 t tx/\Yca 20(YkL owns key)key/\ (loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YmK(strlit "recover_authority")[Yts])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YmK child[Yts]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(Ydv u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfuX call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaE _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YSH warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YBs call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(YkL owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YkL owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YCy fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YmK[Yts]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End QckQ.
Module QckR.
Import Q3B QWk QL9 QRs QaE Qng Qhp Qcjr Q7O QcDf QcDd Qcjn Qcjo QQW Q5A Qa2 Qah Qfv Qaj.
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
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaT Qa8 QY QQ QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qac Qab QIq QHR Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX QhU QwE Qyc Qcv Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qah Qd3 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qas.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qan Qhp QhG QY Qbn.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEP QGy Qcak QbIc QaEv QfG Qdg Qao QcHH Qd3 Qcjt QbMw Qaa Qj5 Q5A QZ QWO Qlt Qa8.
Import Qcjq Q6e QPL QHr QTe Qcjs.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaZ r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in live entry/\Yc7 entry tx ->(live t/\Yc7 t tx) /\ (owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log entry ->Yp6 entry tx fence ->YeG tx log t/\Yp6 t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y42 entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yvh entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybd start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y69 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yh2 after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbN key _(YbK key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkG entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YGj _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5v depth entry _(YJ _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YdyZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YhiK entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YhiM entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvt entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y5e child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YV4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(YhpF t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End QckR.
Module QckS.
Import QRs QWk Qcjh Qay Q3B Qcjr Q7O QcEH QcE4 Qcjn QvW Qcjo Qag Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP Qb2 Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf QwE Qyc Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY QqP Qa7 Qby Qaq QhV QaH Qfv Qj5 QcF Qkf Qf7 Qec Qak QdK QaC Qae QfQ QbU Qas Qaa Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qao QSX Q0j QCx Qaq Qbn QcX Qcay Qcjq Qcjs QcD8 QHr QTe QWO Q5A QxB.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex u/\Yc7 u tx).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YD bs))by(apply YlI;lia).
assert(Hi:w2n(YD bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(Yhj4 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhhe s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(YhjP s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvt s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yvh s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YD bs)) ->reached YcA origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydx YcA=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkX.
- intros;apply W;lia.
Qed.
End Storage.
End QckS.
Module QckT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA Qr7 Qfr Qg8 QcB QbKQ Qj5 Qas QfQ QfG Qbs Qae Qaa QaM Qab QJ QG QQ QT QaH Qfv ProtectedGlobal.
Import Qhx QaG QSN QPL Qv5 Q5A QWM Qao QxB QlD QbKv QHr QF5 QbA QTe.
Open Scope N_scope.
  Lemma Yiu6 frame msg tab pl bo a i:YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->Yi6 pl bo a \/YiR frame msg tab a ->List.In i[64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros(Lo&Hi&Al)Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192/\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(Yo frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite Yo in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yiu7 {F}{Ex:word 64->N->Prop}(x head t:state 64 F)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:let bytes:=w2n packet_end-w2n packet in let layout:=fun s=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in let call:=set_locals ls(dec_clock x)in let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,Yi6 pl bo a \/YiR frame msg tab a ->memory u a=memory head a in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yp3 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->layout call/\live call ->layout t/\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(Layout&Gr&Pair&Words).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhE body call a(proj1 M)(YTx x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout(proj2 Gr)M Ptr Top A(conj(N.le_refl _)Cap)_ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(Yen6 call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top A(conj(N.le_refl _)Cap) (fun k InK=>G k(or_intror InK))D B(fun a Bound _=>Low a Bound)).
- split;[exact(Yvt call t written second hp hp Pair Ptr Top A(conj(N.le_refl _)Cap)D B(fun a _ H=>Low a H)Order)|].
intros a At;rewrite<- (Words a At);apply Word;intros i;exact(Yiu6 _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End QckT.
Module QckU.
Import Q3B QWk QL9 QRs QaE Qcjr Q7O QcDb QckT Qcjn Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfQ QfG Qbs Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH Qfv ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhx QaG QSN QPL Qak Qv5 Q5A QWM Qao QxB QlD.
Import QF5 QbA.
Import Qcjq QEP Qcam Qcas QbRC Qbc Qlp.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yp3 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp3 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yp3 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Yc7 call tx ->(live t/\Yc7 t tx) /\ (w2n log+YP<=w2n tx ->YeG tx log call ->Yp6 call tx fence ->YeG tx log t/\Yp6 t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yi6 pl bo a \/YiR frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(Yiu7 x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhE body call a(proj1 M)(YTx x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YGx call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YvX call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YZ4 frame Fr).
Qed.
End QckU.
Module QckV.
Import Qcjd Qcjf QQW QUN QOE QbIi Q2v QxB Qce QlD Qbn Qc2 Qab Qj5 QSN Q5A Qmm QbKc Qcb3 QDi QVH QI5 QWR Qhx Qcax Qcay Qas QSX QXN QfG QcF QVh Qak QEP QJ Qlh QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qmm QU QaG QQ QaH Qdg QfG QyC Qac Qbm Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition cache_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\forall a,YiR frame msg tab a ->memory last a=memory head a.
Theorem dispatch_from_cache_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->YsN after msg bs ->YPr after msg stop ->Ydu after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->cache_authorization_loop after frame ->initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfo3 depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof(YbD Ya1 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y9z=Some(ValWord msg)).
{ apply(Ye4 call frame 112 msg Active(Ycn call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YsN call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdN raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(YfjJ call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)).
{ unfold Yl in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final&Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as<-.
destruct Fg as(_&_&_&_&Before).
destruct(proj1(proj1(proj1 Live)))as(hp&os&fs&wm&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y5e frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End QckV.
Module QckW.
Import QcC Qaq QckO Qau QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qaq QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Qa8.
Import Q7C QckP Qcjx Qas Qhx.
Import QcCy QbJi SiteTracker QaW Qi7.
Local Definition Yiu8(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks") |panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks") |_=>false end.
Local Example check_parent:collect_sites(Yjw Yiu8)YmK=[Seq YR7 Y7t].
Proof. vm_compute;reflexivity. Qed.
Theorem Yiu9 {F}(sc u:state 64 F)q args:lreach YmK sc q u ->YN q(strlit "validate_authorization_checks")args ->args=[Yts;Var Local(strlit "rec")] /\ exists p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Yts]p ls rt/\ evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\ let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in lreach YmK sc YR7 w/\ QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh/\ evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:Yiu8 q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.QbJi.Yfl8 Yiu8 YmK sc q u _ eq_refl check_parent Path Mark)as(w&Prefix&Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_<-];split;[reflexivity|].
assert(At:lreach YmK sc YR7 w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(YhhN sc w YR7[Var Local(strlit "rec")]At(conj eq_refl eq_refl))as(ls&p&rt&rv&z&E&Run&W&_&Nz).
match goal with H:evaluate(YR7,_)=(None,_)|-_=>destruct(call_none _ _ _ _ H)as(b&loc&sh&v&t&En&Eval&EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End QckW.
Module QckX.
Import panProps.
Import Qbc QcZ.
Import QUN SiteTracker QpN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7L QcB Qd6 Qas Qac QQ Qhx QaT QJ Qaq QU QN QT Qaj QcF Qdu QfZ.
Open Scope N_scope.
Import QqD Qcjs.
Local Opaque evaluate Yi guestAst.
Import QckM QqD Qey QcDQ Qkf.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")YgP=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")YgP=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Lemma YiuA {F}(head u:state 64 F)q f xs b ls rt key: (f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->mapped u ->lreach YgP head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->Ya u(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(Yiu4 f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(Yf2 f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1&A2);destruct getter_lookups as(L1&L2).
unfold Ya in Auth.
destruct Which as[->| ->].
+rewrite A1 in InA;destruct InA as[<-|[]].
destruct(Ydv u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
+rewrite A2 in InA;destruct InA as[<-|[]].
destruct(Ydv u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
Qed.
Import QcCz QcCy QbLU Q7C QckW QbJH Qaj Qbn QaU QaV QpN QqD.
Theorem YiuB {F}(head s t:state 64 F)o lower(P:state 64 F->Prop):mapped s ->lreach YgP head YmK s ->evaluate(YmK,s)=(o,t) ->YaZ o ->lower<=clock t -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach YgP head q u ->lreach YmK s q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->P call ->P t) -> (forall ls1 body1 rt1 rv z b ls rt o' t',QJ.entry_call s(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals s)z)in(exists q,lreach YmK s q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(YEz YmK s P Yme YfqB M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z Mx(YdD no_reads YhH q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(Yqa _ _ _ _ _ _ Lc Path)as Lq.
destruct(YhhO f Write)as[-> |[-> | ->]].
+exact(Writer q(strlit "recover_authority")xs x body ls rt o0 z(or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+destruct(YhhN s x q xs Path Here)as(ls1&body1&rt1&rv&z1&Enr&Er& -> & -> &Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+exact(Writer q(strlit "validate_authorization_checks")xs x body ls rt o0 z(or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.
Theorem YiuC {F}(sc u:state 64 F)q args fn ll shape(owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):mapped u ->lreach YmK sc q u ->YN q(strlit "validate_authorization_checks")args ->QJ.entry_call u(strlit "validate_authorization_checks")args fn ll shape -> (forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) -> (forall p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Yts]p ls rt ->evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in lreach YmK sc YR7 w ->QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->exists key,rv=ValWord key/\P key t/\ Yca 20(YkL owns key)key) ->let entry:=set_locals ll(dec_clock u)in exists key,Ya u(strlit "rec")key/\Ya entry(strlit "authority")key/\ P key entry/\Yca 20(YkL owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(Yiu9 sc u q args Path Here)as(-> &p&ls&rt&rv&z&b&loc&sh&v&t&Enr&Er&Nz&At&En&Run&EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key&Erv&Pt&Q).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(Ydv u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg&_&A&K).
assert(Rec:Ya u(strlit "rec")key).
{ unfold Ya;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold Ya in Rec;rewrite Rec in A;injection A as<-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End QckX.
Module QckY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QrD QcV QeL SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaM QpN.
Import QbJd QaB QaZ QlD QW4 Qtj QT QQ Qac QN Qab Q7H.
Import SourceSemantics Parameters.
Import Q7C Qaj.
Open Scope N_scope.
  Theorem YiuD {F}(s t:state 64 F)key0:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YEe,s)=(None,t) ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->lreach YEe s YmK s/\ exists check fn ll shape ok y,lreach YmK s Y7t check/\ QJ.entry_call check(strlit "validate_authorization_checks")[Yts;Var Local(strlit "rec")]fn ll shape/\ Ya check(strlit "rec")key0/\ evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\ Yx t=Yx y/\memaddrs t=memaddrs y/\be t=be y/\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(Yfks _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(Yfks _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YEe s YmK s).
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
rewrite Dd in Tail;destruct(Yfks _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YM7 _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeN kk(YR7,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YH1 _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhp _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite YejG in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(Yfks _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3s _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach YmK s Yfkq mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold Ya;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(Yaa _ _ _ _ At))as Mm.
pose proof(YI _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(YI _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End QckY.
Module QckZ.
Import QckY QbJH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QrD QeL SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QUN QaM QpN.
Import QbJd QlD QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import Q7C Qaj.
Open Scope N_scope.
Import QcDK QcDI QcDJ Qbn QIC Qkf Qd6.
Lemma YiuE {F} g body(s t:state 64 F)o:evaluate(If g body Skip,s)=(o,t) ->s=t \/lchild(If g body Skip)s body s/\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(YeQJ _ _ _ _ _ _ Run)as[(w&V&E)|(_& ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.
  Theorem YiuF {F}(head last:state 64 F)r(P:state 64 F->Prop)lower(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):mapped head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall s o t,lreach YgP head YmK s ->evaluate(YmK,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t) -> (forall s check fn ll shape ok y key,lreach YgP head YmK s ->P s ->lreach YmK s Y7t check ->QJ.entry_call check(strlit "validate_authorization_checks")[Yts;Var Local(strlit "rec")]fn ll shape ->Ya check(strlit "rec")key ->key<>n2w 0 ->evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->Ext key y/\Yca 20(YkL owns key)key) -> (forall key s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) -> (forall m key o y,lreach YgP head Yi7 m ->Ya m(strlit "authority")key ->key<>n2w 0 ->Ext key m ->Yca 20(YkL owns key)key ->evaluate(Yi7,m)=(o,y) ->YaZ o ->lower<=clock y ->P m ->P y) ->P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(Yhhu head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(YEe,s)=(z,m) ->YaZ z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A&B&_).
rewrite A in E,Test;destruct(YiuE _ _ _ _ _ E)as[<-|(Edge&E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(YiuE _ _ _ _ _ E1)as[<-|(Edge2&E2)];[exact Ps|].
exact(Capture s z m(lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(Yhi0 s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(Yhhx head s(proj1 Mh)Lex)as Zero.
destruct(YiuD s m key Ms Zero Sel K Nz)as(At&check&fn&ll&shape&ok&v&Path&En&Rec&Eval&Eq&Dom&Byte&TimeV).
destruct(Post s check fn ll shape ok v key(Yqa _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv&Q).
pose proof(path_mapped _ _ _ _ Ms(Yaa _ _ _ _(Yqa _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(YI _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m Yfkj=Some(ValWord(n2w 1))).
{ rewrite(Yhhy m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End QckZ.
Module Qcka.
Import Qcjs QWk Qcjh Qng Qcjr Q7O QcDb QWO Qcjp QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV Qbn QaU QcF Qbj.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QbJD QbJB Qfr Qg8 QlD Qaa Qad Qbj.
Import QpN SiteTracker QTe.
Import QbKv QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo QbJd QcDM QcCw Qey Qkf.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yi7=[] /\ allcalls(strlit "validate_authorization_checks")Yi7=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg) /\ YiY s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start YgP head ->lreach YgP head Yi7 m ->evaluate(Yi7,m)=(r,last) ->YaZ r ->lower<=clock last -> (forall q f xs u b ls rt o t,YKw f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YCy s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yf2 _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,YbpF q=true ->lreach Yi7 m q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(YfjM start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(YfjH s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yvh s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymf _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvt s mid written second hp _ Pair H Top(Ymf _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YmJ s h0 hp H0 H)as Eq0;subst h0.
refine(YGx s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(Ymf _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YvX s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yo by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yi7 m YVX mid)by(exact(Yqa _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEz YVX mid Joint(fun _=>false)Yiti Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqa _ _ _ _ _ _ At V)as Caller.
pose proof(Yaa _ _ _ _ Caller)as VC.
pose proof(YbD _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yitj f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Yhi3 m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Qcka.
Module Qckb.
Import QaE Qcjg Qcju Qcjh QcjR QhV Qck0 Qcjk Qcjr QckE Q7O QckH Qdv QdK QckJ QcDR Qcjn Qcjl QckL Qaw QcDW Qcjo QckM Qcf Qkf QcCw Q7C QckQ Qcjz Qag Qa7 QckR QCx Qcjs QckS Qby QHS QaC Qas Qgu QckO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF Qck QO1 QQA Qaw Qr7 Qfr Qg8 QcB QaQ QbKQ Qj5 QaC QbU Qas QfG Qbs Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv QU Qai Qbj ProtectedGlobal Qag.
Import QDi QI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG QWM QbU Qao.
Import QHr QF5.
Import QbLV Qau SiteTracker QTe QbKu.
Import QckU Qcjq QckV Qcjd Qcjf QQW QUN QOE QbIi QxB Qce QlD Qbn Qab Qd3 Qan QaQ Qai Qj5 QSN Q5A Qcb3 Qbj QDi QVH QI5 QHS QWR Qhx Qd6 Qcax QCx Qcay QaC Qas Qay QSX QXN QfG Qaw Qaa QcF QVh Qv5 Qck Qag Qaq QEP Qr7 Qfr Qg8 QJ QT6 QGy QwE Qcar Qdv.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw QbU Qbj QaG Qg8 QQ QaH Qdg QfG QyC Qac Qai QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 Qfv QY QaQ QN QG Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao QckW QbJH Qd6 Qfr.
Import QckX QckZ Qcka QcDQ Qey SiteTracker QHr QUN QpN.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,YiR frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->Yif start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->YsN after msg bs ->YPr after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbF x log) ->Yc7 after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbj.reached_byte_order _ _ _ _ Global),(Qbj.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yzi after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(Yfoo call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfot written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfgd head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y5e frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YD bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Yc7 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)x/\Yc7 x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YkL owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach YgP head YmK sc ->QJ.entry_call sc(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YmK sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Yca 20(YkL owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitf after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfgd head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yd3 y bs tx msg fence first(YkL owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcA call b entry ->mapped entry -> (forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key Ydx YcA=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yca 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(Ylm ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=YkL owns selected in YKw f=true ->List.In f loop_readers ->lreach YgP head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(Yiu4 f)key/\Yca 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key).
{ intros field x Vis Ne.
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(Yiu5 entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach YgP head YmK sc ->P sc ->lreach YmK sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yca 20(YkL owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lq))as Mu.
destruct(YiuC sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YR7 Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuF head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuB head sc y o lower P(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y7t check[Yts;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YkL owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(Yp3 f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuA head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiD f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Yc7 x tx ->(live y0/\Yc7 y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(Yiu2 _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhi9 m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcN u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qckb.
Module Qckc.
Import QfJ Qcaf.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import Qcw QZ QaG Qb6 Qd6 QcPg Qja QjB Qjx Qb1 QN Qat Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcag.
Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) -> ((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yl s msg 32=Word ptr) \/ (exists key,Yl s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Yca 20 owns key)) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->YjB s msg owns/\ (Yoe(Yc9 s) ->Ypx s bs msg(Yc9 s)) /\ YnF owns s.
Proof.
intros Ptr[(key&Low&High&Name)|(key&Name&A&Beyond&Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intro Root;exact(YiHB(Yc9 s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Yca 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YC;rewrite(YoB key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Ymx _ e r _ Ch _(spill_root(Yc9 s)e r Tag))as Eq.
injection Eq as ->.
apply YiH8;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qcb3 QbU QaC Qcb4 Qig Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qb0 Qdv Qan FrameIterationWork Qa4 QaG QaR QQ QaH Qb6 Qai Qb5 QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 Qja QjB Qjx QcB Qb1 QN Qgu QG Qa3 Qay Qco.
Import Qqn QpH Qoo QcO QfY Qq3 Qou Qad Qhn Qbq Qac QT QnY QoI Qo1 Qrz Qjw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qccz QwE Qig.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqR QqI QqF QqG Qya Qd3 Qcd5 QZf QnO Qel Qau Qyc Qfh Qcd3 QceP Qb6L Qb6H QkO Qcg3 QoJ QYg Qnq.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition ordinary_reservation_inputs(start s:S) :=YzS s dir(w2n tx) /\YbG s msg/\ Yaw(Yc9 s) /\YLF s dir/\ (forall ev,YF s ev ->Yl s ev 112=Word msg/\Ybh s ev msg/\Ybn s ev 16=0) /\ Yih4 s bs tx msg fence first/\ Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 s) /\ ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).
Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->YgO start driver s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->w2n(YD bs)+64<=w2n arr+128 ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb9 x ->YbF x log) ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->ordinary_reservation_inputs start s ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\ GW start wide s/\ ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit&Warm&Links&Cache&Fields&Dest&Entry&Roots&Due).
destruct(YiNq s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp&parts&records&zones&index&Hptr&Max&Frozen&Group&Span).
set(base:=fun b len=>owns b len \/ (YeK s hp dir parts records zones b len \/YV index b len)).
destruct(Yih5 s bs tx msg fence first base Group Dest)as(wide&Wide&Incl&TargetSeed).
assert(Cover:Yfw dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h&_&_&_&_&_&Hi&BT&_&_&MF&FH&_&_&_&_&_&_&_&Bds).
change(w2n Yy)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)as(QueryW&Initial&Target).
assert(Stack:Ycr(Yc9 s)).
{ destruct(proj1(proj1 Entry))as(ev&rec&tail&root&stack& (Start&_&e&r&Act&C&Fr&Lo&Hi0&_) &_).
pose proof Start as(A' &C' &_).
unfold YF in Act,A';rewrite Act in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=Yib6 s(w2n tx)wide).
pose proof(Yib8 s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp&Sz&_).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL&LB&BA&AT&AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YB QG.entry_call start cut)by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YA QG.entry_call start cut)by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(YioG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia) (fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base(conj(conj(proj1 W)(Ycc(Yc9 s)s eq_refl Links)) (registered_stack_frame(Yc9 s)s eq_refl Stack))Selected(Yib7 s(w2n tx)wide) (fun b len R=>proj1 R)Sizes x(YVy _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.
Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->YgO start driver s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->w2n(YD bs)+64<=w2n arr+128 ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb9 x ->YbF x log) ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (~YA2 s ->~YBJ s ->ordinary_reservation_inputs start s) -> (forall wide:word 64->N->Prop, (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~YA2 s/\~YBJ s))as[(A&B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&_&Base&W&Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qckc.
Module Qckd.
Import QSj QUj QcH0 Qab Qdv QcGo QcGn Qb4D QbR9.
Import panLang.
Import QcHU QPT Qaa QZ.
Import string.
Import mlstring.
Import QcGq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o Qai Qd3 Qan Qhp QhG QY.
Import panProps.
Import QFk Qb3n Qah Qkf QOF QcHV QDh.
  Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YC b len a) ->forall en mid val packet stop,let owns:=Yaj base packet stop in Y3o en bs tx msg fence first owns ->Yv7 en tx fence ->YbF en log ->Yhnf en msg fence ->Yl en msg 24=Word(n2w 0) ->Yym en msg ->YNN en bs tx msg fence first ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YDo mid bs tx log msg fence first owns/\ (forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns(KeyRegion&Target)InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhpf en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhne en msg fence a(proj1 Env)Field)|rewrite Yo by(pose proof(w2n_lt packet);lia);lia|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:Yv7 mid tx fence/\YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YepN en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YC;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkG x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEO x z a v C);[|exact Ev].
apply(YE1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(Yhng en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YI9 en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yeq0(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qckd.
Module Qcke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qab QN Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import ProtectedGlobal QQ.
Import pan_commonProps.
Import list.
Import Qcaj QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyc Qas Qbs.
Import QxJ QRa Qaj Qad.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&h&_&_&_&H&A&L&_).
exists h;auto.
Qed.
Lemma exit_transfer(s t:S)hp:mapped s ->table_heap_frame s t hp hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Yt7 s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.
Lemma exit_move(s t:S):mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h&H&A&L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yn;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.
Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h&H&A&L).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yn;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qcke.
Module Qckf.
Import QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM Qfv Qdu Qab QJ Qao Qbs QN QT QbL QaH.
Open Scope N_scope.
Import HostMemory.
Import Qcke Qyc QbRC QbRB Qv8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Opaque evaluate Yi guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).
  End Deposit.
End Qckf.
Module Qckg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qao QcB Qbs QJ QQ QG QT QN Qak Qa2 ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import QbR7 Qyc QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiuG {F}(s t:state 64 F)f args p ls rt r:mapped s ->Yg6W f ->QJ.entry_call s f args p ls rt ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(YbN _ _(YbK _ 4)p _ en t _(proj1 M)Run).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(Yak s(strlit "frame_halt")vs[(strlit "err",One)]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qckg.
Module Qckh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbR7 QJ QT QcF QaG QQ QG Qac Qbs Qae Qao Qad Qbn QaU QbJ ProtectedGlobal QU.
Open Scope N_scope.
Import QSR QbD Qdu Qaj Qab Qaq QFP QbR9 Qckg QbR8.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:Yiq start(strlit "evm_empty")).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Lemma YiuH q f args:List.In f Yg6a ->YN q f args ->forall s p ls rt r z,reached root start q s ->live s -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg6c s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg6W f).
{ unfold Yg6W;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg6X s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H(YiuG s z f args p ls rt r Ms Helper Enter Run) (same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma YiuI f args:f<>strlit "create_finish" ->List.In f Yg6a ->Yej root start live(Yuw f args).
Proof.
intros NotFinish Member;refine(Y1Z root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(YiuH q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yuw Ye8 local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma YiuJ q:(q=Yg6d \/q=Yg6e) ->Yej root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg6f s t q child h r Ms Ev Fr(YrS _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem YiuK:forall s r t,reached root start YEu s ->live s ->Ya s(strlit "msg")message ->evaluate(YEu,s)=(r,t) ->YaZ r ->live t.
Proof.
assert(SameLive:forall s t,Yj t=Yj s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yj t)child);rewrite E;exact A. }
unfold YEu;apply(Yg6Y root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(YiuH YEu(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbN6.
+apply YiuI;[discriminate|cbn;tauto].
+apply YiuI;[discriminate|cbn;tauto].
+apply YiuI;[discriminate|cbn;tauto].
+apply YiuJ;now left.
+apply YiuJ;now right.
Qed.
End Catch.
End Qckh.
Module Qcki.
Import QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QjP QcU QdV QCQ Qfv QaWV QdR QSR Qdu QbD Qab QQ QG Qac QY QJ Qaf Qaq Qbn QFP QaU Qao QbJ Qbs QN QT QU Qak QaV QbL QaH.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(YoX(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjc).
Proof. reflexivity. Qed.
Import HostMemory.
Import SourceSemantics.
Import Qcke Qyc Qckh QcGl Qai QaG QcF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate Yi Yjc YEu.
Section Return.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
  Definition returned_creation_site(q:prog 64)(x:S):=exists s ls rt fr mid,caller_path(YoX(strlit "process_message"))Yfp s root entry/\ reached root entry Yfp s/\ QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt/\ let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg/\ evaluate(Yco,call)=(Some(panSem.Return(ValWord fr)),mid) /\ lower<=clock mid/\P mid/\ reached Yjc(set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))q x.
Definition creation_exit_steps:= (forall s ls rt fr mid,caller_path(YoX(strlit "process_message"))Yfp s root entry ->reached root entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->P mid) /\ (forall q args s p ls rt r z,YN q(strlit "state_restore")args ->reached root entry q s ->returned_creation_site q s ->P s ->QJ.entry_call s(strlit "state_restore")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->lower<=clock z ->P z) /\ (forall q args s p ls rt r z child,Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->lower<=clock z ->P z).
End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit(start:S)lower entry last v bs arr tx msg fence first packet:mapped start ->base_addr start=n2w sourceBase ->Yiq entry(strlit "evm_empty") ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start root entry ->evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->Ya entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg(Process&Restore&Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(YaP _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(Yhd _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(Ykr _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
destruct(YSa _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0x _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:YH fr).
{ refine(QBa.YcSt start _ mid _ fr lower Map _ _ _(or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Inside)Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia)Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia)Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached Yjc en q x ->returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,YN q(strlit "state_restore")args ->YcR Yjc en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(reached_trans _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V(TailSite q x Hit)Ps Ent E Flow(Timed _ _ _ _(YbD _ _ _ _ _ _ _ _ _ V Here Ent)E)). }
assert(Discard:Yej Yjc en P Yhns).
{ unfold Yhns.
refine(Y1Z Yjc en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[Yuw Ye8 local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached Yjc en YEu x ->P x/\QaG.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YEu,x)=(r,out) ->YaZ r ->P out/\QaG.YF out fr).
{ apply YiuK;[exact Me|exact Fr|exact(YrS _ _ _ _ _ InTail Empty)|exact same|exact Move|exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(reached_trans _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> &Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr(Yho2 u p ls0 rt0 msg(YJ _ _(proj1 M)_ _ V)Bound Enter0)Here V(TailSite q u Visit)Previous Active Fr Enter0 Exec Flow(Timed _ _ _ _(YbD _ _ _ _ _ _ _ _ _ V Here Enter0)Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(Yhnw Yjc en P fr msg Me same(exit_ev start bs arr tx msg fence first packet)Catch Discard en _ last_(reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Qcki.
Module Qckj.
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
Import panLang.
Import QaC Qas QT QbU Qeg QJ Qab QcB QaT.
Open Scope N_scope.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64) (owns:word64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Replay.
End Qckj.
Module Qckk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QIv QaU QQ QdK QJ Qckj QcB QN Qak Qada Qco.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc QzJ Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Definition creation_undo_rows(s:S)bs arr tx msg fence first:=Yaw s/\exists log0,cache_journal_clear s bs arr tx log0/\ exists pl rows n bo buf address floor,YbX bs tx log0 bo arr floor/\ Ykf s bs pl rows n bo arr tx first log0(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem creation_undo_cache(start s z:S)bs arr tx msg fence first packet args body ls rt r:mapped s ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->process_cache_exit start s bs arr tx msg fence first packet -> (forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->creation_undo_rows call bs arr tx msg fence first) ->process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
exact(process_exit_frame start call(empty_locals call)bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links&log0&Clear&pl&rows&n&bo&buf&address&floor&Bounds&prior&Roll&Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior Ms Links Bounds Roll Low Clear Ev Live).
Qed.
End Qckk.
Module Qckl.
Import QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QcU Qfv Qdu Qab QJ Qao Qbs QN QT QbL QaH.
Open Scope N_scope.
Import HostMemory.
Import Qcke Qyc Qckf Qcki Qckk QcF QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Local Example finish_body:YoE(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Writers.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Writers.
End Qckl.
Module Qckm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QJ Qckj QcB QN Qco.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QJ5 Qckk QcKy Qfg Qfp.
  Lemma YiuL(s:S)bs pl rows n bo arr tx log buf msg fence first floor:YbX bs tx log bo arr floor ->Yaw s ->Yqy s bs pl rows n bo arr tx log buf msg fence first ->creation_undo_rows s bs arr tx msg fence first.
Proof.
intros Bounds Links(ws&kb&X&_&item&address&inner&Placed&_&_&_&Rows&Sep).
split;[exact Links|exists log;split].
- intros w q Live _ b len Seg _ _.
destruct(live_cache_unique s ws item w q(proj1(proj2 Placed))Live)as(-> & ->).
refine(Yi30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r I c k R;exact(Sep r I b len c k(or_intror(or_intror Seg))R).
- exists pl,rows,n,bo,buf,address,floor;split;[exact Bounds|].
destruct Rows as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,inner;exact State|exact Floor].
Qed.
End Qckm.
Module Qckn.
Import QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QcU Qfv Qdu Qab QJ Qao Qbs QN QT QbL QaH.
Open Scope N_scope.
Import HostMemory.
Import Qcke Qyc Qckf Qcki Qckk QcF QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import Qckl QcB Qas Qco Qj5 Qckm QJ5.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yaw s/\Yqy s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Inputs.
  End Qckn.
Module Qcko.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ Qas QT QQ QJ Qckj QcB QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QJ5 Qckk Qfp.
Import QU4 QFe Qckn QcdC Qxw QaG Qao Qbs Qae Qng Qmq.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbX bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Lemma YiuM(s t:S):Yj t=Yj s ->Pre s ->Pre t.
Proof.
intros Eq(L&w&kb&X&B).
split;[exact(Ycc s t Eq L)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
exact(YiQd s t bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)Eq B).
Qed.
Lemma YiuN(s t:S)h top:table_heap_frame s t h top -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pre s ->Pre t.
Proof.
intros Step Names(Links&w&kb&X&B).
split;[exact(YuA s t bs tx msg fence first X h top(proj1 B)Step Links)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
destruct Step as[H T A Cap Bs Ts Dom Byte Keep].
refine(YiS3 s t h top bs pl rows n bo arr tx log buf msg fence first w kb X H T A Cap Dom Byte _ BL ltac:(lia) (fun a _=>Keep a)B).
intros k[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try assumption;apply Names;cbn;tauto.
Qed.
Lemma YiuO(s:S)v:Pre s ->Pre(set_global(strlit "ev")v s).
Proof.
intros Live;pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&A&Cap&_) &_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(YiuN s _ h h);[|intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate|exact Live].
constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
Lemma YiuP(s t:S)child err:mapped s ->YF s child ->YH child ->evaluate(Yh guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")err),t) ->Pre s ->Pre t.
Proof.
intros M A Fr Run Live.
pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&Al&Cap&_) &_).
destruct(Yik4 s t child h err M A Fr Ptr Al Cap Run)as(Frame&_).
destruct(YgkD s child t err M A Run)as(G&_).
apply(YiuN s t h h Frame);[intros;now rewrite G|exact Live].
Qed.
End Transfer.
End Qcko.
Module Qckp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QJ Qckj QcB QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QJ5 Qckk Qfp.
Import QU4 Qckn Qxw Qao Qbs Qmq.
Import Qav Qbp QN QT QbR9 QcGi Qcko QcF.
Definition YiuQ(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")|_=>false end.
Definition restore_free f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"])).
Lemma YiuR:forallb(YaF YiuQ restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable P:S->Prop.
Definition YiuS(p:prog 64)(s:S):=forall q x,reached p s q x ->YiuQ q=true ->P x.
Local Abbreviation G:=YiuS.
Lemma YiuT p(s:S):mapped s ->excludes_site YiuQ restore_free p=true ->G p s.
Proof.
intros M E q x At Mk.
pose proof(YaU _ _ YiuR p s q x(proj1 M)E At);congruence.
Qed.
Lemma YiuU s f args p ls rt:mapped s ->QJ.entry_call s f args p ls rt ->restore_free f=true ->G p(set_locals ls(dec_clock s)).
Proof.
intros M E Ok;apply YiuT;[exact M|exact(YeP _ _ YiuR _ _ _ _ _ _(proj1 M)E Ok)].
Qed.
Lemma YiuV a b(s:S):G a s ->(forall t,evaluate(a,s)=(None,t) ->G b t) ->G(Seq a b)s.
Proof.
intros L R q x At Mk;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma YiuW k sh e p(s:S): (forall v,eval s e=Some v ->G p(set_var k v s)) ->G(Dec k sh e p)s.
Proof.
intros IH q x At Mk;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma YiuX g a b(s:S):G a s ->G b s ->G(If g a b)s.
Proof.
intros L R q x At Mk;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma YiuY(s:S):mapped s ->P s ->G Yhns s.
Proof.
intros M Init q x At Mk;destruct(Ya5 _ _ _ _ At)as[(_& <-)|(u&z&Step&Tail)];[exact Init|].
unfold Yhns,Yuw in Step;inversion Step;subst.
eapply YiuU;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
Qed.
End Locate.
End Qckp.
Module Qckq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QcU QJ Qckj QcB QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QJ5 Qckk Qfp QWc.
Import QU4 Qckn Qxw QaG Qao Qbs Qmq.
Import Qbp QN QT QbR9 QcGi QK3 Qcko QcF.
Import Qckp Qcki QU.
Local Example YiuZ:YoE(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbX bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation G:=(YiuS Pre).
Lemma handler_restores(s:S):mapped s ->Pre s ->G Yg6Z s.
Proof.
intros M Live;rewrite deposit_handler_shape;apply YiuV.
- exact(YiuY _ s M Live).
- intros t E;apply YiuT;[exact(YI _ _ _ _ E M)|reflexivity].
Qed.
Lemma deposit_restores(s:S)child:mapped s ->YF s child ->YH child ->Pre s ->G YEu s.
Proof.
intros M A Fr Live q x At Mk.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
unfold YEu in Step;inversion Step;subst.
- eapply YiuU;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
- lazymatch goal with|Ent:QJ.entry_call s _ _ ?p ?ls ?rt,E:evaluate(?p,_)=(Some(Exception _ ?err),?t)|-_=>assert(Fn:p=Yh guestFn_create_finish)by(rewrite(YEW _ _ _ _ _ _(proj1 M)Ent);exact YiuZ);subst p;pose proof(YiuP bs pl rows n bo arr tx log buf msg fence first floor Bounds(set_locals ls(dec_clock s))t child err M A Fr E(YiuM bs pl rows n bo arr tx log buf msg fence first floor Bounds s(set_locals ls(dec_clock s))eq_refl Live))as Rest;pose proof(YI _ _ _ _ E M)as Mt;refine(handler_restores _ _ _ q x Tail Mk);[exact Mt|eapply(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds t);[reflexivity|exact Rest]]end.
Qed.
Lemma tail_restores(s:S)child:mapped s ->Ya s(strlit "child")child ->YH child ->Pre s ->G Yjc s.
Proof.
intros M Name Fr Live;rewrite deposit_tail_shape;apply YiuV.
- apply YiuX;[|apply YiuT;[exact M|reflexivity]].
apply YiuW;intros v _.
set(a:=set_var(strlit "parent")v s).
apply YiuV;[apply YiuT;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a Yhnq=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YI _ _ _ _ E M)as Mt.
change(evaluate(set_ev Yhnq,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply YiuW;intros err _;apply YiuV.
+apply(deposit_restores _ child);[exact Mt| |exact Fr|].
*unfold YF;cbn[set_var set_locals set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*eapply(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds(set_global(strlit "ev")(ValWord child)a));[reflexivity|].
apply(YiuO _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds).
exact(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds s a eq_refl Live).
+intros u Ex;apply YiuT;[exact(YI _ _ _ _ Ex Mt)|reflexivity].
- intros t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[w]| |]|]eqn:C in E;try discriminate E.
destruct(negb _)in E.
+exfalso;refine(YdxT _ _ _ _ E);reflexivity.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
apply YiuV;[exact(YiuY _ s M Live)|].
intros u Ex;apply YiuT;[exact(YI _ _ _ _ Ex M)|reflexivity].
Qed.
End Locate.
End Qckq.
Module Qckr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QcU Qac Qaq QJ Qckj QcB QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QJ5 Qckk Qfp.
Import QU4 Qckn Qxw Qao Qbs Qmq.
Import Qav Qbp QN QT QbR9 QcGi Qcko QcF.
Import Qckp Qcki QU.
Local Example YiuZ:YoE(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Definition finish_mark(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "create_finish")|_=>false end.
Lemma no_nested_finish:forallb(YaF finish_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable(s:S)(child:word 64).
Local Abbreviation args:=([Var Local(strlit "msg");Var Local(strlit "child")]:list(exp 64)).
Definition finish_location(p:prog 64)(u:S):=forall q x es,reached p u q x ->YN q(strlit "create_finish")es ->es=args/\Ya x(strlit "child")child/\ Yj x=Yj(set_global(strlit "ev")(ValWord child)s).
Local Abbreviation G:=finish_location.
Lemma excludes_finish p u:mapped u ->excludes_site finish_mark restore_free p=true ->G p u.
Proof.
intros M E q x es At Call.
pose proof(YaU _ _ no_nested_finish p u q x(proj1 M)E At)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as(-> &_);discriminate No.
Qed.
Lemma finish_seq a b u:G a u ->(forall t,evaluate(a,u)=(None,t) ->G b t) ->G(Seq a b)u.
Proof.
intros L R q x es At Call;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_decl k sh e p u: (forall v,eval u e=Some v ->G p(set_var k v u)) ->G(Dec k sh e p)u.
Proof.
intros IH q x es At Call;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma finish_if g a b u:G a u ->G b u ->G(If g a b)u.
Proof.
intros L R q x es At Call;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_catch u:mapped u ->Ya u(strlit "child")child ->Yj u=Yj(set_global(strlit "ev")(ValWord child)s) ->G YEu u.
Proof.
intros M Name Eq q x es At Call;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(v&z&Step&Tail)].
- destruct Call as(_& <-);exact(conj eq_refl(conj Name Eq)).
- assert(Mz:mapped z)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
refine(excludes_finish v z Mz _ q x es Tail Call).
unfold YEu in Step;inversion Step;subst.
+eapply YeP;[exact no_nested_finish|exact(proj1 M)|eassumption|reflexivity].
+reflexivity.
Qed.
Lemma finish_tail:mapped s ->Ya s(strlit "child")child ->G Yjc s.
Proof.
intros M Name;rewrite deposit_tail_shape;apply finish_seq.
- apply finish_if;[|apply excludes_finish;[exact M|reflexivity]].
apply finish_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply finish_seq;[apply excludes_finish;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a Yhnq=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YI _ _ _ _ E M)as Mt.
change(evaluate(set_ev Yhnq,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply finish_decl;intros err _;apply finish_seq.
+apply finish_catch;[exact Mt| |reflexivity].
unfold Ya,a;cbn[set_var set_locals set_global globals set_globals locals];rewrite !FLOOKUP_UPDATE;exact Name.
+intros u Ex;apply excludes_finish;[exact(YI _ _ _ _ Ex Mt)|reflexivity].
- intros t E;apply excludes_finish;[exact(YI _ _ _ _ E M)|reflexivity].
Qed.
End Locate.
End Qckr.
Module Qcks.
Import QFe Qco.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbjA Qbj9 QbjB QbRC QZ QT QU Qaa Qao Qbj QaG QaU QQ QxP Qac Qd6 QJ QaV Qaj QFe QcB QY QaQ Qae Qbs Qco.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdC QMD QcdD QwE QRa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdE Qcke Qyc Qckn QJ5 Qra QmC Qab Qas Qfp Qcko.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
  Definition install_key(s:S):=exists key wide,Yl s msg 32=Word key/\ Y7 s bs tx msg fence first wide/\Yca 20 wide key.
Lemma install_cache(s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->Yn0 s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_&w&kb&X&_&item&addr&inner& (Place&Prefix) &Gap&Sep&_).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep(YF6 s w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))).
Qed.
Theorem root_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YF entry child ->YH child ->Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->install_key entry ->Yaw entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms(key&wide&Cell&Tables&Query)Links Publish Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Ygps entry last child msg ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(Ygpu c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZI entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h&_&_&_&Ph&_&_&_&_&_&Gap&Fits&_).
unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
unfold Yl in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:YYK bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YGl entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhr entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (YuA entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links) (conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room y last top(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbj.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yik4 entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(Yhr entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qcks.
Module Qckt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbj9 QbRC QZ QT QU Qao QQ QxP QJ QcB Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdD QwE QRa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdE Qcke Qyc Qckn QJ5 Qab Qas Qfp QWc Qcko.
Import QN Qckr Qcks Qcki Qckp Qckq Qdv Qckk Qckm QcF QcGi.
Import extra.
Lemma Yiua(s:S)p ls rt child:code s=Yi ->Ya s(strlit "child")child ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Definition YGn(s:S):=Pre s/\Reg s/\install_key bs msg tx fence first s.
Lemma Yiub(s t:S)child:mapped s ->YbX bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->Yj t=Yj(set_global(strlit "ev")(ValWord child)s) ->YGn s ->YGn t.
Proof.
intros M Geo Owned Room Eq(Pre0&R&key&wide&Cell&Tables&Query).
pose proof Tables as(h&_&_&_&H&A&Cap&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal(@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal(@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold Yn;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq(YiuO _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s(ValWord child)Pre0)).
- split.
+refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+exists key,wide;split;[unfold Yl;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YGl s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End Qckt.
Module Qcku.
Import QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QcU QdV Qfv Qdu Qab QQ QG Qac QY QJ Qaq Qao Qbs QN QT QU QbL QaH.
Open Scope N_scope.
Import HostMemory.
Import Qcke Qyc Qckf Qcki Qckk QaG QcF QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qckl QcB Qas Qco Qdv Qj5 Qai Qckm QJ5.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yaw s/\Yqy s bs pl rows n bo arr tx log buf msg fence first.
Import Qckn Qckp Qckq Qcko Qai.
Import Qckt Qckr Qcks QcdE QwE.
Local Example root_finish_fn:YoE(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables(pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result(process_input:S->word 64->S->Prop):= (forall s ls rt fr mid,caller_path(YoX(strlit "process_message"))Yfp s root entry ->reached root entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->process_input call fr mid/\Data mid).
Theorem root_exit_steps:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start root entry ->YbX bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet -> (forall call,reached root entry(Yh guestFn_create_finish)call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->root_child_result(fun _ _ mid=>P mid) ->creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->exists mid en fr,mapped mid/\Data mid/\YH fr/\Yj en=Yj mid/\ Ya en(strlit "child")fr/\reached Yjc en q x).
{ intros q x Origin.
destruct Origin as(s&ls&rt&fr&mid&Path&At&Enter&Name&Run&Cut&_&Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(YbD root entry Yfp s _ _ Yco ls rt At ltac:(split;reflexivity)Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:YH fr).
{ refine(QBa.YcSt start _ mid _ fr lower M Base _ _(or_introl eq_refl)Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia)Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia)Sy A). }
pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Named:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))Enter E Flow Cache _).
intros rv ->Exec Diff.
destruct(Origin q x Site)as(mid&en&fr&Mm& (Live&_) &Fr&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact Mm).
assert(Mk:YiuQ q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as(-> &_);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live)q x Tail Mk)as Init.
destruct(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x(set_locals ls(dec_clock x))eq_refl Init)as(L&Bag).
exact(YiuL _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid&en&fr&Mm&Data0&Frame&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> &Ch&Ex).
assert(Act:YF x fr).
{ change(YF(Yj x)fr);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaG.YF x child)in Active;unfold QaG.YF in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YEW _ _ _ _ _ _(proj1 Mx)Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in*.
assert(Fc:Yj call=Yj(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(Yj x=Yj(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(Yj(set_global(strlit "ev")(ValWord fr)(Yj en))=Yj(set_global(strlit "ev")(ValWord fr)(Yj mid)));now rewrite Eq. }
destruct(Yiub bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns mid call fr Mm Geo Owned Room Fc Data0)as(Pre&Reg&Key).
pose proof(YbD root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call z fr r Mx Owned Room Act Frame(Yiua x _ ls rt fr(proj1 Mx)Ch Enter)Nm Key(proj1 Pre) (Publish call Visit)E Flow Cut(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre) (process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End Qcku.
Module Qckv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab Qqv QN Qat Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QaQ.
Import QoA Qa2 QU QnS ProtectedGlobal QavJ QQ QZ.
Import pan_commonProps.
Import Qcah QKn QavM.
Import list.
Import Qcaj QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyc Qb4G QCk QbK.
Local Example collision_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)Ytv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packet_cache_writes(start s t:S)bs arr tx msg fence first packet p rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet -> (p=Yk1 \/ (p=Ytv/\empty_word s)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run(world&item&owns&bytes&Guard&MsgGap&Owned&End&Work&Place&Live&Gap&Apart&Tables).
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(YbN k _(YbK k 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(YbN _ _(YbK _ 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[apply Yih8;auto|exact collision_ws]. }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[->Empty]].
{ intros a Bound;refine(YeDg s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YX4 ->scalar_field[]e).
{ intros d e I;cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSC YX4 s t packet rv Out Empty Fields Run)as(_&Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yo in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:Y7 t bs tx msg fence first owns).
{ refine(YeDV s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h&H&A&Cap&Low&Cache).
all:(pose proof Cache as(_& (_&Slot) &_&Room&Ready);destruct Place as(lo&hi&Min&Forest);pose proof Forest as(tab&_&_&_&_&Eq&Limit&_);unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(YrL s t world bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(YiZ s t h h world item Cache(N.le_refl _)Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YC in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YU in Sep;lia.
Qed.
End Qckv.
Module Qckw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaM QaWV QQ Qac QeR Qab Qaf QJ Qbk Qae Qbs Qak QajA QaA Qcs Qad.
Import QN.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y8v:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YBt _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YDA a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Import Qa2 Qbw QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiuc {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y8v in Run.
destruct(YSa _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y8v;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaE nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbD before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&Frame).
destruct(YaE nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaE nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yp5 in End;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yak updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybf(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 5)nonce_copy(Check key In)before copied None(YJ _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.
Import QFk Qkq QcB QWk QL9 QRs QaE QcGl.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition nonce_fee(tx log fence:word 64)(u:S):=YeG tx log u/\Yp6 u tx fence.
Import Qcgu QfJ.
Lemma YK4 tx log fence(s t:S):Yj t=Yj s ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof. intros E((Links&J) &St);split.
- exact(conj(Ycc s t E Links)(YCn s t tx log E J)).
- change(Yp6(Yj t)tx fence);now rewrite E. Qed.
Section Fee.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(Yv7 s tx fence/\reg s/\nonce_fee tx log fence s).
Theorem Yiud(entry last:S)ret:mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+YP<=w2n tx -> (forall en z v,reached nonce_body entry getter en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) -> (forall en z v,reached nonce_body entry commit en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(commit,en)=(Some(panSem.Return v),z) ->nonce_fee tx log fence z) ->nonce_fee tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(Yiuc entry last ret(fun s=>pre s) (nonce_fee tx log fence)M Init _(YK4 tx log fence)Read _ _ Commit Run).
- intros s t E(C&R&W);split;[change(Yv7(Yj t)tx fence);now rewrite E|].
exact(conj(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(YK4 _ _ _ s t E W)).
- intros u _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros u v h top At(C&R&Fee&St)Frame Names.
split;[exact(Yemw u v bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns(proj1 R)Fence H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below(Names _(or_intror(or_intror(or_introl eq_refl))))Fee St).
Qed.
End Fee.
End Qckw.
Module Qckx.
Import QcD Qaj QT.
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
Import Qas QZ QU QbU QlD QQ Qbv Qxb Qac QJ Qj5 QN QG Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaQ.
Import alignment.
Import HostMemory.
Import QeJ QzM Qra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU Qbv Qxb Qb3W QaQ QbU Qas Qt8 Qkx QaP Qbs QJ QaE QZ Qiz QaH QQ Qac Qkq Qat Qb2.
Open Scope N_scope.
Import QchW Qyc Qcaj Qxj QQN QT Qj5 Qb4H QGe QbJ QaX.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Import QcjN Qckv Qcah Qckl Qckn Qra QJ Qab Qac QJ5 Qmq QfJ Qco QaE QDh Qckw.
Definition creation_watch(msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=YC msg 176 a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YC b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall route last packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdR route msg packet ->reached QG.entry_call start YdR route ->evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) -> (forall key,List.In key Yrt ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybe entry YdR route ->registered route ->Yn0 route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet -> (let cold:=fun s=>Yn0 s bs pl rows n bo arr tx log buf msg fence first in let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in(forall ls rt mid val,let en:=set_locals ls(dec_clock route)in QJ.entry_call route(strlit "account_deployable")YEt(Yh guestFn_account_deployable)ls rt ->reached create_branch route(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->registered en ->cold en ->exit en -> (nonce_fee tx log fence mid/\YDo mid bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid/\Yaw mid/\Yqy mid bs pl rows n bo arr tx log buf msg fence first/\cold mid/\exit mid/\(forall w q,Yaz mid w q ->Yaz route w q)) /\ (forall en mid val,reached create_branch route(Yh guestFn_process_create_message)en ->evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->Ya en(strlit "msg")msg ->registered en ->cold en ->exit en ->(forall w q,Yaz en w q ->Yaz route w q) ->(nonce_fee tx log fence en/\YDo en bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->Yaw en ->Yqy en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->YdS start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init(Deploy&Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s/\Yn0 s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,Yj v=Yj u ->P u ->P v)by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,Yj v=Yj u ->Q0 u ->Q0 v).
{ intros u v E(T&C);split.
- exact(Ygz u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,Yaz s w q ->Yaz route w q) /\Q0 s/\(nonce_fee tx log fence s/\YDo s bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\Yaw s/\Yqy s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(Back&T& (Fees&J&Same) &Ln&w&kb&X&Pack).
split.
{ intros a q Z;exact(Back a q(Yp4 v u a q Z(f_equal Yx(eq_sym E)) (f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal(@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj(F0 u v E T)(conj(conj(YK4 _ _ _ u v E Fees)(conj(Yhph u v bs tx log msg fence first owns E J)SameV))(conj(Ycc u v E Ln)_))).
exists w,kb,X;exact(YiQd u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdR route create_branch route).
{ rewrite(proj2 YrZ);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yepv route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world&item&kept&bytes&_&_&_&_&W&A&L&G&B&T).
exact(Yih7 start last bs arr tx msg fence first world item kept W A L G T(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(Yepw route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(Yepu route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia) (proj1(F0 route en eq_refl(conj Reg Cold))) (proj2(F0 route en eq_refl(conj Reg Cold)))Live)as(J&R&Ln&Bag&C&L&Back).
refine(conj L(conj(conj Back(conj(conj R C)(conj J(conj Ln Bag))))_)).
refine(YtR _ en z _(strlit "evm_empty")_ Ex).
exact(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+intros en z v To Ex T Name(Back& (R&C) &J&Ln&Bag)Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg)R C Live Back J Ln Bag).
+intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_intror(conj eq_refl E))Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_introl eq_refl)Ex Live).
Qed.
End Qckx.
Module Qcky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiP QhU Qas QT Qag QSj Qdv QPT Qaw Qav Qan Qah Qa7 Qno Qd1 QcT QQ QcY Qbv Qai Qci QfT Qaf QJ QbX QcTV QcTh QT1 QcPf Qagk Qfp Qj5 QY Qks QN QG QlJ Qco Qjb QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yiue(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:forallb(YaF Yiue YmW)(functions guestAst)=true/\ forallb(YaF Yiue YjX)(functions guestAst)=true/\ Yiue QG.entry_call=false/\Yiue(Seq YgB YoO)=false/\ excludes_site Yiue YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yiuf input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yaw s ->YbF s log ->Y3o s bs tx msg fence first owns ->Yym s msg ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjn t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_) ((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUV start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached YeH st p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG).
{ intros p u Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5P input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y75 input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiRX input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(YvC s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y6d s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiue(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(Yli Yiue start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qaw.Yac _ _ _ D)U P Ob(reached_trans _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
exact(YiS6 X ws kb YeH st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Seed).
Qed.
End Qcky.
Module Qckz.
Import QcD Qfg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiP QhU Qas QT Qag QSj Qdv QPT Qaw Qan Qah Qa7 Qno Qd1 QQ QcY Qbv Qai Qci Qaf QJ QbX QcTV QcTh QT1 QcPf Qagk Qfp Qj5 QY Qks QN QG Qco Qjb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcD Qfg Qas Qab.
Open Scope N_scope.
Import Qra Qyc QmC Qb3 QaQ Qau.
Import Qcky QjE QWc QJ5.
Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yaw s ->YbF s log ->Y3o s bs tx msg fence first owns ->Yym s msg ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall stop:word 64,Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start s bs arr tx msg fence first packet ->Yjn t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ Yn0 t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ (forall v q,Yaz t v q ->Yaz s v q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_) ((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUV start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached YeH st p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG).
{ intros p u Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5P input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y75 input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiRX input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(YvC s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y6d s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiue(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(Yli Yiue start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qaw.Yac _ _ _ D)U P Ob(reached_trans _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
intros stop Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YYM bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp&Pin).
pose proof(proj2(Y9l bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(YiRz stamp X ws kb YeH st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)as Post.
split;[exact(proj1(Y9l bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YF6 t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ynn ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(YiT t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qckz.
Module Qcl0.
Import QcD Qya.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qas QT QPT QbU Qan Qai QJ QJ5 QYN Qj5 QN QG Qd3 Qco QZI QQ Qah Qac Qb3p Qb3o Qhp QhG Qb3n QY Qaf Qaa Qb4C QcB Qat QSj Qdv.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qckz Qra Qyc QeP.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:let owns:=Yaj base packet stop in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Y3o en bs tx msg fence first owns ->YbF en log ->Yym en msg ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yaw en ->Yqy en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->registered mid/\Yaw mid/\Yqy mid bs pl rows n bo arr tx log buf msg fence first/\ Yn0 mid bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start mid bs arr tx msg fence first packet/\ (forall v q,Yaz mid v q ->Yaz en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yo;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yaw mid/\YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall q,q=a ->memory mid q=memory en q).
{ refine(YiMK _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiMM _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y9R _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YC;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkG x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEO x z a v C);[|exact Ev].
apply(YE1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln& (Wide&Reg) &_).
pose proof(Yey mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world&kb&X&Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle&Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End Qcl0.
Module Qcl1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QT QU QFk QQ QbEn Qac QJ Qab QFe QcB Qkq Qco.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yiug:= (forall en z v,reached body entry(Yh guestFn_get_account)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yv7 en tx fence ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yaw en ->Yv7 z tx fence/\ reg z/\ Yaw z) /\ (forall en z v,reached body entry(Yh guestFn_modify_state_commit)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yv7 en tx fence ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->Yaw en ->reg z/\Yaw z).
Theorem Yiuh:mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->Yv7 entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->Yaw entry ->Yiug ->reg last/\Yaw last.
Proof.
intros M Run Init Cold Owned Room Links(Read&Commit).
set(P:=fun s:state 64 F=>reg s/\Yaw s).
assert(SameP:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s t E W). }
refine(YfVW entry last ret(fun s=>Yv7 s tx fence/\P s)P M(conj Cold(conj Init Links))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(Yv7(Yj t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg(C&R&W)Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(Yemw pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(Yhr pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(YuA pre updated bs tx msg fence first owns h top(proj1 R)Frame W).
- intros en z v At Arg(C&R&W)Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End Qcl1.
Module Qcl2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QfJ Qbw QT QU QFk QQ QcGo QcU QbR9 Qkm Qd6 QJ Qcl1 QcB Qkq Qkf QN Qco.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition Yiui:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcU.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yca 20 wide key ->reg en wide ->Yv7 en tx fence ->Yiug en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem Yiuj(s t:state 64 F):let call:=Yuw(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcU.creation_body entry call s ->lower<=clock t ->YhoA s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->Yaw s ->Yiui ->evaluate(call,s)=(None,t) ->reg t owns/\Yaw t.
Proof.
intros call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y6l s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcU.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Yiuh en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide M Execute Ren Cold(or_introl Owned)Room(Ycc s en eq_refl Links) (Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final&L).
pose proof(Ygz fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(conj(Yd3 _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact(Ycc fin(set_locals(locals s)fin)eq_refl L)].
Qed.
End Nonce.
End Qcl2.
Module Qcl3.
Import Qya.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qas QT Qdv QcGr QbU Qan Qah QQ Qac Qai QJ QaV QYN QZI Qcl2 QcZp Q5S Qj5 Qb4D QY QG Qd3.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len) ->YbX bs tx log bo arr floor ->YbF en log ->wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet ->reached QG.entry_call start(Yh guestFn_process_create_message)en ->w2n msg+176<=w2n packet ->Yiui en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(YmC(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YQh u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
exact(proj2(Yifv u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower(Yh guestFn_get_account)getter msg packet).
{ destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia)Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E) (Arg key Key)Query R ColdG)as(After&Final&_).
split;[exact After|split;[exact Final|]].
exact(proj2(YiML _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket)To Ev ltac:(lia)Room Sub(ex_intro _ key(conj(Arg key Key)Query)) (YiMM _(or_intror(or_introl eq_refl))getter lower bs tx msg fence first wide key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto) (Arg key Key)Query)R Links)).
Qed.
End Qcl3.
Module Qcl4.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE QgL Qas QT QU QD4 Qdv QcGj Qb3b QlD Qan QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 QDh Qj5 QN QG Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE QaC Qca7 QcH2 Qas Qcl2 Qcl3 Qd3 Qan Qdv QcB QbU Qae Qkq Qab QfJ.
Theorem creation_prefix_registered input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbX bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->Yaw entry ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->reg call/\Yaw call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg((Storage&Key) &Names&_)Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(Yho0 entry s msg tx fence M Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUx _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(Yhr entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhog entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
pose proof(YigO entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute(YIp entry z Data Dom Byte Links))as Lt.
destruct(Yiuj entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns marked s(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room Lt(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Inc)as(Rs&Ls).
exact(conj(Ygz s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs) (Ycc s call Frame Ls)).
Qed.
End Qcl4.
Module Qcl5.
Import QcD Qfg.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE Qbw QgL QbfY Qas QZ QT QU QD4 Qdv QPT QcGj Qb3b QlD Qan Qah QaE QaM QQ QcU QdV Qbv Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq QT1 QcPf Qagk Qfp Qs5 QDh Qj5 QY QN Qdf QG Qay Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->Yaw entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yda stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Yda stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUV start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(Yho0 entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUx _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yhnl entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y6d z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yda stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YuB stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YIp entry z Data Dom Byte Links)as W.
pose proof(YvC z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y6l z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YoH z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiS2 stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YUG en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yci en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y6l m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YoH fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YmC creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiRY stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qab Qfg Qra Qyc QmC Qb3 QaQ Qau Qay QaE.
Import QjE QJ5.
  Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->Yaw entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yj call=Yj s ->Yqy entry bs pl rows n bo arr tx log buf msg fence first ->Y7 call bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start entry bs arr tx msg fence first packet ->Yqy call bs pl rows n bo arr tx log buf msg fence first/\ Yn0 call bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start call bs arr tx msg fence first packet/\ (forall v q,Yaz call v q ->Yaz entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E(ws&kb&X&Old)Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YYM bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp&Pin).
pose proof(proj2(Y9l bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(Y9l bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YF6 call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ynn ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(YiT call bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qcl5.
Module Qcl6.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgL Qas QZ QT QU QD4 Qdv QPT QcGj Qb3b QlD Qan Qah QaE QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 QDh Qj5 QY QN QG Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl2 Qae Qkq QaC Qas QZ QT QU QUj Qdv QPT QcH2 QcGr QcH1 QbU Qan Qaa Qah QaE QQ QcGo Qac Qai QbR9 QcHU QJ QaV Qab Q5S QcH0 QDh QcGu QcB QNX QcGp Qj5 Qkf Qb4D QcGs QY QaQ Qat QG Qd3 QaM QdV QcU QGy QcHH QcHV Qbs QxP QSj.
Theorem creation_transfer_origin input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbX bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->Yaw entry ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->forall(after:S)hp child,table_heap_frame call after hp hp ->Yl after child 112=Word msg ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ Y7 after bs tx msg fence first wide/\ Yl after msg 8=Word fence/\Yl after fence 152=Word(n2w 0) /\ Yl after msg 24=Word(n2w 0) /\Yym after msg/\ transfer_fields after msg tx fence child wide/\ (forall a,YC msg 176 a ->memory after a=memory entry a) /\ (forall b len a,owns b len ->YC b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target&previous&TargetCell&Gr&Operand).
destruct(Yhpf entry bs tx msg fence first owns previous target Gr Operand Sender)as(YLQ&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YLQ b len).
assert(Protect:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>YSJ msg fence a \/YC msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YC b len a)).
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[Field|Field];[exact(Yhne entry msg fence a(proj1 Env)Field)|unfold YC in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbX in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbX in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold YbX in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YC b len a).
{ intros a[Fields|(_&_&b&len&R&C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YC;lia]. }
assert(BroadKey:Yhnh entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd3 entry bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoC entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(YmC(Yh guestFn_process_create_message)entry _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)InnerPath Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YQh u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfqe u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root InnerPath)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yho0 entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUx _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(Yhr entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj TargetTables(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhog entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct(YhoD entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen marked s(fun st=>commit_rows st tx fence)ltac:(intros u v E Q;change(commit_rows(Yj v)tx fence);now rewrite E) (path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room BeforeSeen Nonce Inc)as(Rows&Rs&K).
pose proof(Ygz s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(Yj call)tx fence);now rewrite Frame).
pose proof(YQq call after bs tx msg fence first protected hp hp(proj1 Rc)ltac:(apply Protect;left;left;left;right;right;right;right;right;auto)HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal(@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b&len&R&Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(YGl call after bs tx msg fence first hp hp protected(proj1 Rc)H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_&_&E8&E152).
assert(WordAt:forall i,i+8<=176 ->Yl after msg i=Yl entry msg i).
{ intros i Fit;unfold Yl;apply Carry;left;right;unfold YC.
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:Yl after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold Yl;rewrite(Carry(msg+n2w 8)%w ltac:(unfold seen,fields,YSJ;tauto));exact E8|].
split;[unfold Yl;rewrite(Carry(fence+n2w 152)%w ltac:(unfold seen,fields,YSJ;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(YI9 entry after msg(WordAt 32 ltac:(lia))Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _(ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End Qcl6.
Module Qcl7.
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
Import QdB Qln Qat Qau Qa8.
Open Scope N_scope.
Import Qbs.
Import QaE.
Definition Y9P(tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=w2n log+YP<=w2n a/\w2n a+8<=w2n tx/\ exists b len,owns b len/\YC b len a.
End Qcl7.
Module Qcl8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qao QZ QaG QadX Qam QaN QaI QaP QaD QJ Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qavs QadY QadZ QadX Qada QFJ Qdg QaG Qai Qao Qa2 ProtectedGlobal Qf9 QU QaD QG QQ Qac QN QT QJ Qab.
Import Qavu QRx.
Lemma Yiuk {F}(s t:state 64 F)child msg bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n(msg+n2w 48)%w<scratchStart ->evaluate(YyE,s)=(Some(panSem.Return rv),t) ->Yl t msg 48=Word bank.
Proof.
intros M Fr Ev Msg Bank Err Low Run.
set(a:=(msg+n2w 48)%w)in*;change(memory t a=Word bank).
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfH(strlit "ev")200)(Const(n2w 0)))(Seq YdCd(Seq YdCe YdCh))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybm _ _ _ _ First)as(Lu&Gu),(Ybm _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbQ _ _ _ _ _ _(Ybg s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Wu&_).
destruct(YbQ _ _ _ _ _ _(YdJ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeEl y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeEm z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybkk YdCh last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCh eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy;[exact Wu|apply(heap_away_child child a Fr Low);lia].
Qed.
  Theorem Yiul {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)YyE)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkQ h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->evaluate(YkQ,h)=(Some(panSem.Return rv),t) ->YfnP h h msg -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ (forall a,w2n a<scratchStart ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run(bank&Bank&Cell).
destruct(YeEq start h t lower child msg rv keys Check M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
split;[exact Keys|].
intros a Low;destruct(classic(a=(msg+n2w 48)%w))as[->|Away];[|exact(Words a Low Away)].
change(Yl t msg 48=Yl h msg 48);rewrite Cell.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCb h t _ Run)as(err&Err).
destruct(YdCa h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaE journal_call YyE h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCk h u(proj1 Mh)Snap Call)as(Frame&Names).
refine(Yiuk u t child msg bank err rv(YI _ _ _ _ Call Mh)Fr _ _ _ _ Low Rest).
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
Qed.
End Qcl8.
Module Qcl9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qao QaG QadX QaP QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QadX QFJ Qdg QaG Qai Qao Qa2 ProtectedGlobal QU QG QQ QN QT QJ Qab.
Import QRx Qcl8 Qbs Qad Qae Qb2 Qng.
Import alignment.
Import ListNotations.
Definition Yium:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma Yiun:forallb(fun k=>call_global_check k(preserves_key k 4)YyE)Yium=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiuo {F}(start h t:state 64 F)lower child msg rv hp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkQ h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->evaluate(YkQ,h)=(Some(panSem.Return rv),t) ->YfnP h h msg ->Yn h hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame h t hp hp/\ (forall k,List.In k Yium ->FLOOKUP(globals t)k=FLOOKUP(globals h)k).
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Saved Ptr Al Max.
destruct(Yiul start h t lower child msg rv Yium Yiun M B U P At Time Fr Ev Msg Snap Run Saved)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact Keys].
constructor;[exact Ptr|unfold Yn;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;right;left;reflexivity|apply Keys;right;right;left;reflexivity|exact Dom|exact Byte|].
intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qcl9.
Module QclA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ Qmm QU QcF Qah QaM QQ QcU QaH QdV QfG Qac Qai QJ QFe QcB Qkq QbKQ Qj5 QbS Qfv QY QG Qeo Qbs Qco QcS5 Qbqi Qagk QhU Qag Qbv Qxj Qaf.
Open Scope N_scope.
Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s/\Yaw s).
Definition Yiup(start:state 64 F):=forall s ls rt child z,caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->reached creation_body entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->forall after last hp,table_heap_frame call after hp hp -> (forall key,List.In key Yrt ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry YaA after ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->opened_child_layout after child ->YmY after child ->Yl after child 112=panSem.Word msg ->Ydu after child msg ->linked after ->reg last ->YiMR after msg fence owns ->linked last.
Definition Yiuq:= (forall s ls rt child z,caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->reached creation_body entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiMR call msg fence owns ->linked z).
End Creation.
Theorem Yiur input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->Yiup entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->Yiuq entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns.
Proof.
intros D start U P Origin0 Root0 PacketOwned MsgEnd Tail s ls rt frame mid Path At Enter en Name Run Cut((Group&Catalog) &Links)FinalMid Fields.
pose proof(YbD creation_body entry Yfp s(strlit "process_message") [Var Local(strlit "msg")]Yco ls rt At ltac:(split;reflexivity)Enter)as VisitCall.
pose proof(reached_trans _ _ _ _ _ _ Root0 VisitCall)as Root.
assert(Origin:wrapper_packet_origin start lower Yco en msg packet).
{ destruct Origin0 as(o&l&r&A&B&C&T&L&H&V).
exists o,l,r;exact(conj A(conj B(conj C(conj T(conj L(conj H(reached_trans _ _ _ _ _ _ V VisitCall))))))). }
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycm _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yh3v input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(After:YbE after bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhr en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(Storage:forall key,List.In key Yrt ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try(apply Keys;cbn;tauto).
destruct Origin as(o&l&v&Seen&Bound&_&_&_&_&Next).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals l(dec_clock o))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUV start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(reached_trans _ _ _ _ _ _ From Next)as Here.
exact(eq_trans(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ after C(proj2 ws_pointer_after_init) (reached_trans _ _ _ _ _ _ Here Visit))) (eq_sym(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ en C(proj2 ws_pointer_after_init)Here)))). }
destruct(Tail s ls rt frame mid Path At Enter Name Run Cut(conj(conj Group Catalog)Links)after last hp Frame Storage(reached_trans _ _ _ _ _ _ VisitCall Visit)OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(YfnJ en bs tx msg fence first owns Group)) (conj After(YuA en after bs tx msg fence first owns hp hp Group Frame Links)) (Ygz mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)FinalMid) (YiMU en after msg fence owns hp Fields ltac:(lia)Frame))as(Final&L).
exact(conj(Ygz last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Final)(Ycc last mid Exit L)).
Qed.
End QclA.
Module QclB.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaC QfJ Qas QZ QT QcQ Qdv QbFm QbBN QcH6 QcF QbU QiS Qan Qaa Qao QcHJ QcHL Qjf Qam Qbj QaG Qah QaE QbJ QaU QQ QfP Qp4 Qac Qai Qbm Qd6 QbG QdK QdC Q5M Qaf Qaq QJ QcHG Qab QFe Qcan Qcao Q5S QcB Qkq QbAw Qj5 QcHH QcHI Q1c QY QN Qat QG Qae Qbs Qis Qak QbAv Qd3 Qco.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeZ(strlit "move_ether")=true/\YeZ(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import HostMemory.
Import QaQ.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Yius(Inv:T->Prop) (s:T)lower bs tx msg fence first owns:= (forall p,reached startup s prologue p ->Yj p=Yj s ->lower<=clock(snd(evaluate(prologue,p))) ->forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Y7 z bs tx msg fence first owns ->Inv z) /\ (forall x ls z h top value,let en:=set_locals ls(dec_clock x)in mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->table_heap_frame en z h top ->Inv x ->Inv z).
Theorem Yiut input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (exists dst,Yl s msg 32=Word dst/\Yca 20 owns dst) ->YF s child ->YH child ->Yl s child 112=Word msg -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbX bs tx log bo arr floor -> (forall en,reached startup s move en ->YbF en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhw s child(rec+n2w 103)%w) ->commit_rows s tx fence -> (exists from,Yl s msg 16=Word from/\Yca 20 owns from) ->forall Inv,Yius Inv s lower bs tx msg fence first owns ->YihL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&FromS&QF)Inv(MoveInv&EmitInv)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg Links Final IXold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yj p)child);now rewrite Frame).
assert(LinkP:Yl p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycn p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvB Yk8):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq YvB Yk8)(YD9 p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YYO p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p YvB(YD9 p msg))by(eapply reached_child;[exact Both|constructor]).
assert(From:Yl p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yeq(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(YhpI start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybq8(globals s)).
{ change(Ybq8(globals(Yj s)));rewrite Same;destruct Path as[R|Ch].
- exact(YdyH start caller(proj1 M)R).
- exact(ProofBatch0118.QcHL.YhpO start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yo in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ (forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\(Yaw x ->Yaw z)).
{ clear IXold Final Links;clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbD _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yj p)tx fence);now rewrite Frame).
assert(Dst:Yl p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yl z msg 32)Frame)Target)).
destruct(YhpE p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcN x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydaj p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhr p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp RegP(Sub _ _(or_intror(conj eq_refl eq_refl)))Room F _ _);now rewrite G. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto).
pose proof(YQq p en bs tx msg fence first owns h h(proj1 RegP)Protect F Rows)as RowsEn.
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
destruct(YhpG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Range Sub Covered Sender Recipient QF QD Away J Geo ltac:(unfold high;intros;lia) (fun u v val key Read Ou Addr Operand Ru Body Time a Later=>Yhop input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(reached_trans _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room Sub Addr Operand Ru)RowsEn Full Run Cut)as(Rz& (_&Hi) &Wa).
split;[exact Rz|split;[exact Hi|]].
intro Prev;exact(YihJ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Sub Sender Recipient QF QD J Geo RowsEn Full Run Cut(Ycc x en eq_refl Prev)). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbD _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Ygz x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfZq in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;split.
+exact(proj2(proj2(Move site args x body ls rt r z Here Caller Enter Run Flow Cut))Links).
+exact(MoveInv p To Frame CutP site args x body ls rt r z Here Caller Enter Run Flow(proj1 Final)).
- apply bool_decide_spec in Emit;subst f.
destruct(YcN x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:Yhw p child floorA)by(change(Yhw(Yj p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->Yhw u child floorA).
{ intros q u actual Path H;apply(Yuy p u child floorA Fr Fresh);intros w Later.
refine(YYX input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(reached_trans _ _ _ _ _ _ Rp At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
assert(Sys:Yiq en(strlit "vm_system_address")).
{ apply(YrS _ _ _ _ _ Hit);change(Yiq s0(strlit "vm_system_address")).
exact(Y3O _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.QbBN.system_word). }
pose proof(YfDp input ctxt s0 k p en child floorA D(proj1 M)Rp At Ap Fr(AtEmitter site x args Caller Here)Low)as Layout.
pose proof(proj1 Re)as(h&os&fs&warm&Ptr&Al&Max&_).
pose proof(YfAR en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(YfAP en z emitter h value(or_introl eq_refl)Me Ptr Al Max Run Words)as(top&HF&Names&Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(YuA en z bs tx msg fence first owns h top(proj1 Re)HF(Ycc x en eq_refl Links)).
Qed.
End QclB.
Module QclC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QZ QT Qdv QcHN QbU QiS Qan Qaa Qah QaE QQ Qac Qai QJ QcS5 Q5S QbFp QcB QOn Qj5 QN Qat QG Qd3 QclB Qcao Qco QdZ Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yiuu(msg te a:word 64):=YiMQ msg te a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Definition Yiuv(child a:word 64):=YfZw child a \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w.
Lemma Yiuw {F}(s:state 64 F)msg te owns a:YiMR s msg te owns ->Yiuu msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[W|R];[exact(YiMT s msg te owns a Seed W)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct R as[->| ->];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yiux child rec a:YH child ->w2n rec+104<=w2n child ->Yiuv child a ->Ye9 child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[W|R];[exact(YfZx child rec a Fr Gap W)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(O:forall j,j=168 \/j=176 ->Ye9 child rec(child+n2w j)%w/\w2n child<=w2n(child+n2w j)%w).
{ intros j J;split;[split|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct R as[->| ->];apply O;auto.
Qed.
Theorem Yiuy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let startup:=Yh guestFn_frame_start in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiMR s msg fence owns ->YfnF s child ->Yl s child 112=Word msg ->YbX bs tx log bo arr floor -> (forall en,reached startup s(Yh guestFn_move_ether)en ->YbF en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhw s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yaw s ->forall Inv,YihK Inv ->Inv s ->Yius Inv s lower bs tx msg fence first owns ->reg t/\Yaw t/\Inv t/\ (forall a,Yiuu msg fence a \/Yiuv child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields(Active&Fr&Empty&rec&Cur&Low&Gap)Link Geo Journal Logs Ready Run Cut R Links Inv Frames Initial Effects.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&Bt&Tf&Fm&Mf&_).
set(watch:=Yiuu msg fence).
assert(Watch104:watch(msg+n2w 104)%w)by(left;left;right;right;reflexivity).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet)by(intros a A0;pose proof(Yiuw s msg fence owns a Fields A0);lia).
assert(Cover:forall a,watch a ->exists b len,owns b len/\YC b len a).
{ intros a A0;pose proof(Yiuw s msg fence owns a Fields A0);exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|unfold YC;lia]. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a A0;pose proof(Yiuw s msg fence owns a Fields A0);destruct Geo as(_&Hgeo&B&A&_);lia. }
destruct Fields as((_&Code) &_&Target&_&sender&Sender&Query&_).
pose proof(YhpR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(ex_intro _ owns(conj Sender(conj Query(proj1 R))))))as Actions.
pose proof(Yiut input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(conj Sender Query)))as Transfers.
set(both:=fun a=>watch a \/Yiuv child a).
assert(WithStack:YfZz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns both s lower).
{ intros en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Live).
split;[|exact Live];split;[exact Rt|].
intros a[W|Field];apply Keep;[left;exact W|right;exact(proj2(Yiux child rec a Fr Gap Field))]. }
refine(YihM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s t child rec ret lower both(or_introl Watch104)_(path_mapped _ _ _ _ M Root) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room Active Fr Empty Cur Low Gap Code Link WithStack Frames Initial(Transfers Inv Effects)Run Cut R Links).
intros a[W|H];[left;exact(proj2(Range a W))|right;exact(proj1(Yiux child rec a Fr Gap H))].
Qed.
Theorem Yiuz input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let startup:=Yh guestFn_frame_start in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiMR s msg fence owns ->YfnF s child ->Yl s child 112=Word msg ->YbX bs tx log bo arr floor -> (forall en,reached startup s(Yh guestFn_move_ether)en ->YbF en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhw s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yaw s ->reg t/\Yaw t/\ (forall a,Yiuu msg fence a \/Yiuv child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links.
destruct(Yiuy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links(fun _=>True)ltac:(split;intros;exact Logic.I)Logic.I ltac:(split;intros;exact Logic.I))as(Post&End&_&Keep).
exact(conj Post(conj End Keep)).
Qed.
End QclC.
Module QclD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QiS Qao QZ QT.
Import Qaa Qjf QbRC QOn.
Open Scope N_scope.
Definition Yiv0(fr rec a:word 64):=w2n rec+104<=w2n a/\Yg6o fr a.
Lemma Yiv1 {F}(s t:state 64 F)fr rec msg:YH fr ->w2n rec+104<=w2n fr ->Yhw s fr(rec+n2w 103)%w ->Yl s fr 112=Word msg -> (forall a,Yiv0 fr rec a ->memory t a=memory s a) ->Yhw t fr(rec+n2w 103)%w/\Yl t fr 112=Word msg.
Proof.
intros Record Gap Logs Link Keep.
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
split.
- apply(Ydy9 s t fr _ Record Logs).
intros a A Loc;apply Keep;split.
+rewrite Yo in A by lia;lia.
+intros i I E;subst a;destruct Loc as[L|E].
*destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in L by lia;lia.
*apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia.
- unfold Yl;rewrite Keep;[exact Link|].
split;[rewrite Yo by lia;lia|exact(YZ4 fr Record)].
Qed.
Lemma Yiv2 {F}(s t:state 64 F)fr rec:YH fr ->w2n rec+104<=w2n fr ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YfnG s t ->forall a,Yiv0 fr rec a ->memory t a=memory s a.
Proof.
intros Record Gap Cur(_&Keep)a(High&_).
apply(Keep rec Cur);intro E;subst a;rewrite Yo in High by(pose proof(w2n_lt fr);lia);lia.
Qed.
End QclD.
Module QclE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb0 Qao QclC QclD Qbu QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yiv3 {F}(after head:state 64 F)child rec msg te:YH child ->w2n rec+104<=w2n child ->Ybh after child msg -> (forall a,Yiuu msg te a ->memory head a=memory after a) -> (forall a,Yiuv child a ->Yiv0 child rec a ->memory head a=memory after a) ->Ybh head child msg.
Proof.
intros Fr Gap(A&B)Low High.
assert(Field:forall i,i=168 \/i=176 ->memory head(child+n2w i)%w=memory after(child+n2w i)%w).
{ intros i I.
assert(Slot:Yiuv child(child+n2w i)%w)by(right;destruct I as[->| ->];auto).
apply High;[exact Slot|].
destruct(Yiux child rec _ Fr Gap Slot)as((Outside&_) &Bound).
split;[lia|intros j J;apply Outside;cbn[List.In]in J|-*;tauto]. }
unfold Ybh,Y8 in*.
rewrite(Field 168(or_introl eq_refl)),(Field 176(or_intror eq_refl)), (Low _(or_intror(or_introl eq_refl))),(Low _(or_intror(or_intror eq_refl)));auto.
Qed.
End QclE.
Module QclF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 QZ QU Qcl Qaa Qah QQ Q6d Qnh Qai Qaf QJ Qbu QCQ QbP Qf0 Qfv QN QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.
Local Opaque guestAst Yi evaluate.
Theorem Yiv4 input ctxt s0 k lower after child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YaA after ->lower<=clock after ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->w2n msg+176<=scratchStart -> (forall i,i=152 \/i=160 ->exists tab,Yl after msg i=panSem.Word tab/\w2n tab+88<=scratchStart) ->Ybh after child msg.
Proof.
intros D start U P At Time Child Msg Sized Tabs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkT _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YJ _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YP3 after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx YbqP L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cx YbqP Lookup)as ->.
unfold Ya in Child,Msg;cbn[set_var set_locals locals]in Child,Msg.
rewrite FLOOKUP_UPDATE in Child,Msg;injection Child as ->.
change(Ya x(strlit "msg")msg)in Msg.
lazymatch type of Body with evaluate(_,_)=(Some(panSem.Return _),?z)=>rename z into mid end.
change(lower<=clock mid)in Time.
change(Ybh mid child msg).
destruct(YTc input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg Msg Sized)as(_&Heap).
assert(Bound:forall i,i=152 \/i=160 ->w2n(Y8(memory x)msg i)+32<=scratchStart).
{ clear -Sized Tabs Heap;intros i I;destruct(Tabs i I)as(q&Slot&Fit).
change(Yl mid msg i=panSem.Word q)in Slot.
unfold Yl in Slot;rewrite Heap in Slot.
- unfold Y8;rewrite Slot;change(w2n q+32<=scratchStart);lia.
- rewrite Yo by(assert(scratchStart<dimword 64)by reflexivity;lia);lia. }
destruct(YdDP input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg _ Sized Msg(Ybt x msg 152)Bound)as((tab&_&A&B) &K&_).
rewrite !Ybt in A,B;split;[injection A as A;injection B as B;exact(eq_trans A(eq_sym B))|exact K].
Qed.
End QclF.
Module QclG.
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
Import QeF QaC QaD Qb9P QbNM QbcE QbcF QcX Qas QZ QT QU QqS Qan Qah QSQ QQ QbM QtS Qn9 Qac Qai QJ Qab QnN QY QaK QaQ QQ8 QN Qat Qau QG QKR QaT Qy7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>Yfr x tx 8 20).
Local Abbreviation BK:=(fun x:S=>Yfr x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yj y=Yj x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->evaluate(Yec 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y/\P y.
Theorem Yiv5(s t:S)key ret:reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj2 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_pre_state_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgYf bs pl rows n bo arr tx log builder msg fence first P Tx s u key Tables Ms Phase B Addr Mark I)as(Ru&Ku&Bu&Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj2 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
exact(YgYg bs pl rows n bo arr tx log builder msg fence first root start Map P Frame Block Witness u t key ret AtTail Ru Bu(YEQ s u key Addr Mark)Tail Iu).
Qed.
End Account.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YC b len a ->memory y a=memory x a) ->P x ->P y.
Theorem Yiv6 root(start s t:S)key ret:mapped start ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Yiv5 bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(YvG x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Yl4 x y 8 "addr" tx(Yq row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(YgYi bs tx msg fence first O BsR TxR MsgR P Carry x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yl(Yj en)tx 8=Word(Yq row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YpW x y bs(Yq row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgYi bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yq row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem Yiv7 {F} base root(start s t s0:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->YHE root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(Yiv6 bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
Theorem Yiv8 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfvq bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yfvq bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yfvr HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Yiv5 bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_pre_state_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yfvs bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yfvs bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Be&_).
refine(Yfvt bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+intro a;exact(YfYK x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+intros hp;exact(Yf3I x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(Yfvw bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yfvu bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QclG.
Module QclH.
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
Import QaC QbNC QhU QmC QcD Qjo Qhc Qb9A Qyu Qb9E QcX QZ QT Qag Qa2 QU Qb9F QDO Qu3 Qv8 Qan Qvx Qah QaE QSQ Qd1 Qng QQ QbM QcY QtS QZM Qac Qai QoN QhN Qaf QJ QbX QclG QaS Qcv QnN QY QRm QaK QaQ QQ8 QN Qat QG Qae Qy7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yiv9 {F}(s t:state 64 F)low ret:code s=Yi ->YaK low(globals s) ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof.
intros C Init Run;refine(Yh2 _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.
Theorem YivA input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yu9 t bs pl rows n bo arr tx log builder msg fence first L/\ frozen(YHp(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf2C s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHp(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YHE(Yh guestFn_get_pre_state_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf45 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(Yiv7 bs(Yh guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(Yiv9 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf2D s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf2X s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YC in Cell;lia.
Qed.
Lemma YivB {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbN _ _(@YnJ F key) (Yh guestFn_get_pre_state_account_optional)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YivC input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yn s hp ->Yf2U s t tx hp ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YivA input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydf s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(Yiv9 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Ydf t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf2V s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YivB s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YC in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YC in Cell;lia|].
exists log,YP;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf2X s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YC in Cell;lia.
Qed.
Theorem YivD input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(Yiv8 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YivC input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
Theorem YivE input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_pre_state_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya6 start ws ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->Ych t ws bs/\YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YF6 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ynn ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QZ.Yl in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YHE(Yh guestFn_get_pre_state_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf45 en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(YfvH ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yam t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O ws s t).
{ exact(Yiv7 ws(Yh guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YC;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YQo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yiv9 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(YiZ s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_pre_state_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(Yt3 s hp item Ready b len Seg);lia.
Qed.
End QclH.
Module QclI.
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
Import Qbw QaD Q2h Qyu QWc Qbk2 QFj QT QU QbjK Qaw Qan Qvx QaE Qd1 QQ QbM QcY Qdc Qac Qai QbB QJ QbX Qab QclH Qfn QhJ QnN QY QN QtL QG.
Open Scope N_scope.
Import ListNotations.
Local Example pre_decl_k:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma get_pre_state_account_shape:Yh guestFn_get_pre_state_account=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Theorem YivF input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YoS x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_pre_state_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya6 start ws ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(Ypj a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl) (YcX a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_pre_state_account)s(Yh guestFn_get_pre_state_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_pre_state_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YoN s en tx 8 20 key E Phase)as Tx.
pose proof(YoN s en bs 72 20 key E Block)as Bs.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YivE input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Origin Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key Tx Bs(Ad _ Addr)Cache Place).
- exact(YivD input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_pre_state_account)s)as Visit.
rewrite get_pre_state_account_shape in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yeb _ _ _ _ _ _ _ _ pre_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Yke _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_pre_state_account)s YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygq9 start b u hp Map(Yac _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhn b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygr9 b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(YgZG b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(YxE b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>YgZG b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
End QclI.
Module QclJ.
Import QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import QhU QgL Qas QT Qag QU Qan Qah Qa7 QaE Qno Qd1 QQ QcY Qbv Qai Qaf QJ QbX QT1 QclI Qagk Qj5 QY Qks QaQ QN QG Qay Qco Qjb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qra Qyc QmC Qb3 QaQ Qau Qay QaE.
Import QWc QJ5.
Import Qfg QcD.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yaw s ->Ycj s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->Yqy s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yn0 t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ Yqy t bs pl rows n bo arr tx log buf msg fence first/\ (forall w q,Yaz t w q ->Yaz s w q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span(ws&kb&X&_&item&address&L&Place&Loc&JGap' &Empty&Rows&Sep) (world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew&Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUV start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached YeH st p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG).
{ intros p u Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5P input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y75 input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(YvC s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(YlY s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(YivF input ctxt s0 k lower YeH st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
assert(Bag:Yqy t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(Yey t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+intros b len Bad;contradiction.
+intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed&Prefix).
pose proof(YF6 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/Ynn ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(YiT t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QclJ.
Module QclK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxj QZ QT Qa2 QU QcHR QcHQ Qao QaG QaE QaL QQ Qac Qlh QhA QhN QJ Qab Qfp Qpf QN Qae QU4.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Import HostMemory.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y3a)Yrt=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YivG raised(s t:T)child ret bs pl rows n bo arr tx log buf msg fence first ws kb X:YH child ->mapped s ->YF s child ->evaluate(Y3a,s)=(YdN raised ret,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjn t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Fr M Ev Run Before After Old.
pose proof Old as((hp&os&fs&warm&H&A&Max&_) &_).
set(Q:=fun x:T=>Yn x hp/\memaddrs x=memaddrs s/\be x=be s/\ forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(YhpZ Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&K).
unfold Q,Yn;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte K))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ _(P' &Dom&Byte&K).
unfold Yn in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(fun a _=>eq_refl)))). }
destruct End as(P&D&B&L).
refine(YiS3 s t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H P A(conj(N.le_refl _)Max)D B _ Before After(fun a _=>L a)Old).
intros k I;exact(YbN k _(YbK k 5)Y3a(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run).
Qed.
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YGC(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yj v=Yj u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y3a,u)=(YdN raised rv,v) ->P v.
Theorem YivH raised(s t:T)msg key ret:mapped s ->YF s child ->Yao s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaM,s)=(YdN raised ret,t) ->P s -> (forall en fin v,reached YaM s(Yh guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(YhpW raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(YhpX raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbN _ _(@YnJ HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
End QclK.
Module Qyq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QJ QY QqP Qcg QgF Qbg QaW Qbv QaH Qfv Qj5 QcF Qae Qas QcB QcY QVb QxO Qd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QJ QY QqP Qcg QgF Qbg QaW Qbv QaH Qfv Qj5 QcF Qae Qas QcB.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QgF Qas QT QU QcH4 QcGr QcH6 Qao QcH5 QaW Qbg QcY Qbv QVb QxO QJ Q7L QcB Qj5 QY QN QG Qd3.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
Import Qj5 Qya QG QJ QY Qab QU Qbv Qa5.
  Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N)p(en:state 64 F)msg packet:=exists site ls(ret:state 64 F),let entry:=set_locals ls(dec_clock site)in reached QG.entry_call start YcQ site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ (ret=ret/\ lower<=clock site/\ Ya entry(strlit "msg")msg/\Yn entry packet/\reached Ybe entry p en).
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybd start pl ->exists nib,FLOOKUP(globals en)YaG=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(YFB input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Ykv input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo1 input ctxt s0 k out p en D R(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->YgO start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qyq.
Module QclL.
  Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qat Qas QaC QbU Qyq.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o Qai Qd3 Qan Qhp QhG QY QU Qyq.
Import panProps.
Import Qb3n Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QbG QFk Qb4E Qd6 Qww Qbs.
Import panLang.
Import QfZ Q0j Qb3q Qdu Qb4D Q5S Q0i Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcHH QcGr Q5S QbLe QcGs.
Local Abbreviation getter:=(Yh guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall a,watch a ->w2n world<=w2n a) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y9R getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YkG x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEO x z a v C);[|exact Ev].
apply(YE1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWY body ->Ye8 Yme(phrase_tree_check YU4 Y9V 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto. }
assert(Empty:Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YQq s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(YepR body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YQh z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YRw z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YQh z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YV4 x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkG x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEO x z a v Code);[|exact Ev].
apply(YE1 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QclL.
Module QclM.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau QoN Qat Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ QaE Qit QdB QcB Qab QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf Qb3 QcD QmC QoA Qhc QhU QwE Qyc Qfg Qcv Qag Qdv QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L Qd3 Qai QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t -> ((p=commit/\YbF s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Yca 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ynn w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(YiT s bs tx msg fence first owns _ Tables(YiT s bs tx msg fence first X other Group Extra)). }
assert(Q:Yca 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YC b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
assert(Sub:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YC b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\ YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\ forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(Yfqd s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybd start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yh2 p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yn in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ych t w bs).
{ exists lo,hi;split;[exact Min|].
apply(YrL s t w bs lo hi(Yq item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply YkX|].
unfold YC;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yaz t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(YiZ s t h top w item Ready Grow(Yap _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(Yt3 s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YC in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(Yd3 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yd3 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yd3 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QclM.
Module QQR.
  Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QQ QN QT Qao.
Open Scope N_scope.
Import QcB Qaj QbMg Qab QaV Qaq QcF QJ Qaf QY QfP QdK Qak Qac Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpB:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeZ(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import Qcap QRa QwE QYr Qyc Qcf QdC.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclM QbMW Q2Q QcHH Qdv QbLe Qj5 Qai Qd6 QvW Qas QG Qyq.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\ exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\ Yca 20 owns sender/\Yca 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet -> (forall s,reached move en commit s ->YbF s log) ->YbX bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YQq u v bs tx msg fence first _ h top Tables(or_introl(YkX _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YO7 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YLr en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\YbF u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower b u v key value D Start U P(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(YihO en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj2 YhpB)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 YhpB)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet -> (forall s,reached prologue p commit s ->YbF s log) ->YbX bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YVd Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(reached_trans _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(reached_trans _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End QQR.
Module QclN.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaj9 QfI QaD QT QU QQ QaWV Qac Qab Qaj Qaf QJ Qbk QN Qa2b Qae Qbs Qak QajA QaA Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(YdbA(strlit "r")) (Seq add_amount(Seq(Ydb8(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YivI {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YSa _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaE(YdbA(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbC before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaE add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydi copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YJ _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YtZ F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yj sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YE9];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaE(Ydb8(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YdbE sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydb9 sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaE commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Yp5 in Return;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yak updated _ _ _ _ _ _ _ _(YJ _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagb QT QU QbMX Q6Z QaM QQ Qac QdK Qaj Q4k Qaf Qaq QJ QbD QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydat[]move=Some receiver_balance_suffix/\ Ydat receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMV QajC Qbs Qae Qad QcF QfP.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeZ(strlit "acct_copy")=true/\YeZ(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjP Qab.
Local Opaque Yi.
Theorem YivJ {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) -> (forall p args,YN p getter args ->YcR move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yhd _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydb1 en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YdbW en pre R M Init Same Read At)as Before.
destruct(YdbX en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(YftB u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTx u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbD _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.YivI s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykr _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QclN.
Module QclO.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhx Qdp Qbl QT QU Qb4C QcF QQ Qac Qd6 QdK QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3o QcX Qb2 QT Qag Qan Qah QQ Qai Qaf QJ Qcv QaQ QN QG Qb3n Qhp QhG.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaC Qb2 Qas QZ QT QIq QHR QU Q0i QbU QaE QQ Qac Qd6 QJ QcB Qae Qa0.
Import alignment.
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
Import QaC Qas QZ QT QU Q0i Q1F QbU QaE QQ Qac Qd6 QJ Qab Qaj QcZo Q5S QcB Qkq QNX Qae Qbs QE7 Qww.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QaQ Qb2 QQ QN QT Qao QcB Qaj QbMg Qab QaV QcF QJ Qaf QY QfP QdK Qak Qac Qae Qad QU.
Import panProps.
Import Qcap QwE Qcf.
Import HostMemory.
Import QbMW Q2Q QcHH Qdv QbLe Qj5 Qai Qd6 QvW Qas QG.
Import QL9 QRs QWk Q3B QcjW Qcat Qck5 Qcjh QwB QxJ QhV QcB QZI QcZo QcZp Qb3o Q7L Qyq QclL QclM QQR QclN Qd2 Qd3 Qay QcGr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(tx log fence:word 64)(s:T):=YeG tx log s/\Yp6 s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yt7 s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows tx log fence(with_count rn s) ->fee_rows tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qd2.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(KeyOwn:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbD getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YepL getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEX YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkG x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YEO x z a v(proj1 Mx));[|exact Ev].
apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yh2 child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yrx child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YD bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbF en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(YnC en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbF u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzs en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(YyN en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Ywz tab key val value Mu ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Ywz,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y15 en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeZ(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall u,reached move en commit u ->YbF u log) ->YbX bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YQq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YO7 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YLr en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(YivJ en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QclO.
Module QclP.
Import Qcl7 QaE QFe QJ5 QU4 Qfp QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa2 QaG QQ QaH QfG QyC Qlh QJ Qab QO1 QcB Qj5 Qfv QN Qae Qbs Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao Qcb3 QclK QcHQ QcHR QcHH QbRC Qaa QZ Qxj Qckw.
Section Creation.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y3a)Yrt=true.
Proof. vm_compute;reflexivity. Qed.
  Import QcD Qfg.
Lemma creation_read_suffix raised(s t:S)child ret:YH child ->mapped s ->YF s child ->evaluate(Y3a,s)=(YdN raised ret,t) ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->owns(n2w 88)(w2n bs+80-88) ->live_child_cache s ->transfer_fields s msg tx fence child owns ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) ->nonce_fee tx log fence s ->Yaw s ->Yqy s bs pl rows n bo arr tx log buf msg fence first -> (forall v q,Yaz t v q ->Yaz s v q) /\ (live_child_cache t/\transfer_fields t msg tx fence child owns) /\ nonce_fee tx log fence t/\Yaw t/\Yqy t bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl t msg i=Yl s msg i) /\ forall a,Y9P tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix((Group&Cat) &Cold&Cache) (Rows&Link&Src&Dst)BL LX Fence Fees Links(w&kb&X&Bundle).
pose proof Group as(hp&os&fs&warm&H&A&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
set(Q:=fun x:S=>Yn x hp/\memaddrs x=memaddrs s/\be x=be s/\ Yl x child 112=Word msg/\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(YhpZ Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&Child&K).
unfold Q,Yn,Yl;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ Cells(P' &Dom&Byte&Child&K).
unfold Yn in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+unfold Yl;rewrite(Cells _(YZ4 child Fr));exact Child.
+intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P&D&B&L&Keep).
assert(Keys:forall k,List.In k Yrt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 5)Y3a(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world&item&_&Place&Before&_).
pose proof(Fits _ _ Prefix)as(_&_&Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia) (Keys(strlit "ws")ltac:(cbn;tauto))Before Place)as(Z&_).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(QclO.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX(Keys _(or_introl eq_refl))Fees)|].
split;[exact(YuA s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(YiS3 s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X H P A(conj(N.le_refl _)Max)D B Keys BL LX(fun a _=>Keep a)Bundle).
- split.
+intros i Fit;pose proof(Fits _ _ Owned);unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt packet);lia);lia.
+intros a(_&Hi&_);apply Keep;destruct Group as(_&_&_&_&_&_&_&_&BT&FM&_);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room F _ _).
all:exact(YbN _ _(YbK _ 5)Y3a ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
+exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Keys(strlit "ws")ltac:(cbn;tauto))Cold Cache).
- refine(conj(YQq s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold Yl;rewrite Keep; [exact Sa|rewrite Yo by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite Yo by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.
End QclP.
Module QclQ.
Import Qcl7 Qya QjB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaM QQ QaH Qdg QfG Qac Qai QJ Qab QO1 QcB Qj5 Qfv QY QN QG Qbs Qco QcHR QYN QZI Qd3 Qan QaC QbU Qas QcGs Qat QbKQ QclD Qaa QcHT QiS QcH4 QcQ QcHH QclJ QcPf QGy QwE QJ5 QaE Qao Qd6 Qay.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcD.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->wrapper_packet_origin start lower pre x msg packet ->reached QG.entry_call start Ya1 depth ->reached Ya1 depth pre x ->Yeq cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya x(strlit "addr")key ->Yca 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->Yaw x ->Yqy x bs pl rows n bo arr tx log buf msg fence first ->live x ->transfer_fields x msg tx fence frame owns -> (forall w q,Yaz fin w q ->Yaz x w q) /\ (live fin/\transfer_fields fin msg tx fence frame owns) /\ Yaw fin/\Yqy fin bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl fin msg i=Yl x msg i) /\ forall a,Y9P tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub Name Query Al Low W Bag(R&Cold&Cache) (Q&Link&Src&Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&A&Max&BT&TF&FM&MF&_).
set(watch:=fun a=>Qat.YC msg 176 a \/Y9P tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo&Hi&_)];lia. }
assert(Inside:forall a,YC msg 176 a ->YC fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YC;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len/\YC b len a).
{ intros a[A0|(_&_&SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub Save Name Query)as Updates.
destruct(YiMK _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiMM _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns D O U P Read Cut BL LX ltac:(lia)KeyEnd W(Y6d x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf&Pf&BagF&Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yl fin msg i=Yl x msg i).
{ intros i Fit;unfold Yl;apply Kf;left;unfold YC.
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcGs.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F&Top&_);change(w2n frame+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yl;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb);split.
+exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End QclQ.
Module QclR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhx Qdp Qbl QT QU Qb4C QcF QQ Qac Qd6 QdK QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3o QcX Qb2 QT Qag Qan Qah QQ Qai QJ Qcv QN QG Qb3n Qhp QhG.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaC Qb2 Qas QT QHR QU QbU QaE QQ Qac Qd6 QJ QcB Qa0.
Import alignment.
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
Import QaC Qas QT QU QbU QaE QQ Qac Qd6 QJ Qab QcB Qbs.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs Qb2 QQ QN QT Qao QcB QbMg Qab QcF QJ QY QdK Qak Qac QU.
Import panProps.
Import Qcap QwE Qcf.
Import HostMemory.
Import QbMW Qj5 Qai Qd6 QvW Qas QG.
Import QWk Q3B QcjW Qcat Qcjh QwB QhV QcB QZI Qb3o Q7L Qyq QclL QclM QQR QclN Qd2 Qd3 Qay QcGr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qya.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3o QaC Qas QT QU Qb4C QbU Qan Qah QQ Qac Qai Qd6 QJ Q7L QcB Qj5 QY QN QG Qbs Qd3.
Import QclO QcGs QcGr.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000[] (Qd2.callees(Yh guestFn_account_deployable)++Qd2.callees(Yh guestFn_get_account)++Qd2.callees(Yh guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check(Choice:YWY getter):List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.
Theorem creation_read_fee(Choice:YWY getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgO start getter en ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yai _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yap _ _(proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(KeyOwn:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGs.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time _ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbD getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yai _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)Inside)as(Kb&_).
rewrite(Qag.Yap _ _(proj1 Checked)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YepL getter en call Choice(proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEX YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y5r getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y5r getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(Y22 input ctxt s0 k getter en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yai _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At)as(Kb&_).
exact(Qag.Yap _ _(proj1 Checked)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkG x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YEO x z a v(proj1 Mx));[|exact Ev].
apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yh2 child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yrx child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YD bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- split.
+exact(Y9R getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y22 input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem creation_read_region_fee(Choice:YWY getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Qj5.wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YepM en bs tx msg fence first owns ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below(key&extra&Addr&Gr&Operand)Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(fun b len=>owns b len \/extra b len)en mid val key D U P Nib Sponge Bl Arr Floor(Qya.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin)Root Room(fun b len B=>or_introl(Sub b len B))BK KL Below Addr Operand(conj Gr(proj2 Init))Run Time Rows).
Qed.
End Reads.
End QclR.
Module QclS.
Import Qcl7 Qya QjB QSj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qa2 QU QaG QaM QQ QaH Qdg QfG Qac Qai Qbm Qlh QhN QJ QaV Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs Qco QxQ QcHR Qd3 Qan QaC QbU Qas QaL QbKQ QclD QcHT QiS QcQ QGy QwE QJ5 QaE Qao QhA Qay.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import Qcb3 QclP QclQ Qmq QcHQ QT6 QaH Qyc QclK.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YGC(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yj v=Yj u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y3a,u)=(YdN raised rv,v) ->P v.
Theorem creation_dispatch_entry raised(s t:T)msg key ret:mapped s ->YF s child ->Yao s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaM,s)=(YdN raised ret,t) ->P s -> (forall en fin v,reached YaM s(Yh guestFn_get_pre_state_account)en ->Yj en=Yj s ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(YhpW raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(YhpX raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbN _ _(@YnJ HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import Qckw QclR.
Import QcD.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->wrapper_packet_origin start lower Ya1 depth msg packet ->reached QG.entry_call start Ya1 depth ->Yeq cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(Ya1,depth)=(YdN raised v,finish) ->lower<=clock finish ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YF depth frame ->Yl depth msg 8=Word fence ->Yl depth fence 152=Word(n2w 0) ->Yl depth msg 24=Word(n2w 0) ->Yym depth msg ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->nonce_fee tx log fence depth ->Yaw depth ->Yqy depth bs pl rows n bo arr tx log buf msg fence first ->live depth ->transfer_fields depth msg tx fence frame owns -> (forall w q,Yaz finish w q ->Yaz depth w q) /\ (live finish/\transfer_fields finish msg tx fence frame owns) /\ nonce_fee tx log fence finish/\Yaw finish/\Yqy finish bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl finish msg i=Yl depth msg i) /\ forall a,Y9P tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_&Link&_&key&Addr&Query).
destruct(Place key Addr)as(Al&Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,Yaz s w q ->Yaz depth w q) /\ (live s/\transfer_fields s msg tx fence frame owns) /\ nonce_fee tx log fence s/\Yaw s/\Yqy s bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl s msg i=Yl depth msg i) /\ forall a,Y9P tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Back& (L&F) &Fee&C& (w&kb&X&Bundle) &Keep&Band);split.
{ intros vv q Z;apply Back;exact(Yp4 b a vv q Z(f_equal Yx(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YK4 _ _ _ a b E Fee)|].
split;[exact(Ycc a b E C)|split].
- exists w,kb,X;exact(YiQd a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yl;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(YihY a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E) (f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YRE raised depth finish frame msg fence v(proj1 Md)Active(Ycn depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back& (L&F) &Fee&C&B&Words&Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev&Next&Ft&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Ycn dispatch frame 112 Ms Rec ltac:(lia)eq_refl) (eq_trans(f_equal(fun x=>Yl x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yl x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yl x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back& (L&F) &Fee&C&B&Words&Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaP _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C0&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key D U P Nib Sponge Bl Arr Floor(Qya.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source) (reached_trans _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low C B L F)as(Rev&Next&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.
End QclS.
Module QclT.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfY QJ5 Qbu QJ QaH Qd6 QaQ QSj QnO Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YivK(entry opened head:S)bs tx msg fence first(owns:word 64->N->Prop):w2n msg+176<dimword 64 ->YbG entry msg -> (forall a,YC msg 176 a ->memory opened a=memory entry a) -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl opened msg i) ->Yym opened msg ->(exists dst,Yl opened msg 32=Word dst/\Yca 20 owns dst) ->Y7 head bs tx msg fence first owns ->YbG head msg/\Yym head msg/\ exists key,Yl head msg 32=Word key/\Yca 20 owns key/\Y7 head bs tx msg fence first owns.
Proof.
intros Fit Order Keep Words Place(dst&Name&Query)Tables.
split.
- pose proof(Yr2 entry opened msg ltac:(lia)Keep Order)as Warm.
unfold YbG,Y8 in*;unfold Yl in Words.
rewrite(Words 152 ltac:(cbn;auto)),(Words 160 ltac:(cbn;auto));exact Warm.
- pose proof(Words 32 ltac:(cbn;auto))as Target.
split;[exact(YI9 opened head msg Target Place)|].
exists dst;exact(conj(eq_trans Target Name)(conj Query Tables)).
Qed.
End QclT.
Module QclU.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX QbZ.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qbq Qb6 QaH QJ Qab Qha.
Import QceQ.
Lemma YivL {F}(s t:state 64 F)rv:code s=Yi ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->clock t+2<=clock s.
Proof.
intros C E.
destruct(YaB YE driver s)as(k&K).
destruct(Yai8 _ _ _ _ E K)as(fin&j&Trace&_).
inversion Trace as[st Off|st y last h rest On Run Work More];subst.
- cbn[Yar eval Yc9 set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate.
- exact(Yil7 s t(Yc9 s)rv C E(prefix_entry s)On).
Qed.
End QclU.
Module QclV.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcTj QfY QJ5 Qfa Qai QJ QaH QG Qb6 QSj QnO QL9 QfJ Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QclU QcO Qaf QbS QGy QwE Qqs Qfh Qnq QRs QaG Qb0 Qa3 QL9 Qf7 Qad QcTo QuW.
Theorem creation_reservation input ctxt s0 k cut(entry after head finish:S)rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbF head log ->YbG entry msg -> (forall a,YC msg 176 a ->memory after a=memory entry a) ->Yym after msg ->transfer_fields after msg tx fence child owns ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->ordinary_range_roots start(cut+1) ->ordinary_range_debits start(cut+1) ->YeG tx log head ->Yp6 head tx fence -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl after msg i) ->YzS head dir(w2n tx) ->YLF head dir ->YF head child ->Yl head child 112=Word msg ->Ybh head child msg ->Yl head child 16=Word(n2w 0) ->ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields((Tables&_) &Cold&_)Roots Debits(Links&Journal)Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Transfers&_).
destruct(Ycm _ _ _ U P)as(Up&Sp).
pose proof(YivL head finish rv(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Run)as Ticks.
destruct(YivK entry after head bs tx msg fence first owns ltac:(pose proof(w2n_lt packet);lia)Warm Keep Words Placement(proj2(proj2(proj2 Fields)))Tables)as(Order&Place&key&Name&Query&Owned).
assert(Low:w2n bs<=w2n Yy).
{ destruct Tables as(hp&_&_&_&_&_&Bound&Before&After&Fm&Mf&Top&_);lia. }
pose proof(YitQ head bs pl rows n bo arr tx log buf msg fence first Base(YlI bs Low)LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj(Ycc head(Yc9 head)eq_refl Links) (conj Cache(conj _(conj _(conj _(conj Roots Debits)))))))).
- intros ev E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
split;[exact Handle|split;[exact Child|unfold Ybn;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world&kb&X&Bundle).
refine(YiSN input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At Up Sp(YiC _ _ Setters)Auth(Y4Y start cut(cut+1)ltac:(lia)Transfers)ltac:(lia)_).
intros Root Fields2;exact(YiS7 head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.
End QclV.
Module QclW.
Import Qcl7.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfY QJ5 Qai QJ QaH QG QY QSj QnO QL9 Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QcO QGy QwE Qqs Qfh Qnq QRs QaG Qb0 Qa3 QL9.
Import QclV Qfv Qb6H Qb6L QO1 Qcb3.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qckw QcD.
Definition creation_prepared(after:S)msg tx log fence frame wide(post:S):=nonce_fee tx log fence post/\transfer_fields post msg tx fence frame wide/\ (forall i,i+8<=176 ->Yl post msg i=Yl after msg i) /\ (forall w q,Yaz post w q ->Yaz after w q) /\ forall a,Y9P tx log wide a ->memory post a=memory after a.
Section Sites.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
  Definition replay_sites_for(ready:S->Prop)msg tx log buf dir floor fence first packet stop owns(after last:S) (frame:word 64):=let live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->ready post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->~YA2 head ->~YBJ head ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).
Definition child_replay_sites:=replay_sites_for(fun _=>True).
End Sites.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->YeG tx log head/\Yp6 head tx fence/\ (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl after msg i) /\ (~YA2 head ->~YBJ head ->YzS head dir(w2n tx) /\YLF head dir/\ YF head frame/\Yl head frame 112=Word msg/\Ybh head frame msg/\ Yl head frame 16=Word(n2w 0)).
Theorem creation_replay_from_heads input ctxt s0 k(entry:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall p s,reached YaA after p s ->YbF s log) ->YbG entry msg -> (forall a,YC msg 176 a ->memory after a=memory entry a) ->Yym after msg ->transfer_fields after msg tx fence frame wide ->creation_launch_facts ->replay_sites_for start lower bo arr pl rows n bs ws(creation_prepared after msg tx log fence frame wide)msg tx log buf dir floor fence first packet stop wide after last frame/\ (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->YA2 head \/YBJ head ->YeG tx log head/\Yp6 head tx fence/\Yl head msg 32=Yl after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee&Untouched&Words&More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit&Cache&Ev&Handle&Link&Height).
pose proof(reached_trans _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite<-Init in Step.
exact(Step(reached_trans _ _ _ _ _ _ Root ToHead)U P Seeds Run Cut Room Base BL LX(Names _ _ ToHead)Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.
End QclW.
Module QclX.
Import Qcl7 Qcl9 QVH QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QfG Qaw QbS Qaa QcF QVh QEP QJ Qca QT6 QGy QwE Qcar Qdv.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca Qa2 QU QwB Qaw QbU Qbj QaG Qah QQ QaH Qdg QfG QyC Qac Qai Qbm QFJ QhN QJ QaV Qab Qaj QO1 QcB Qj5 QbS Qfv QY QRx QN QG Qbs Qba Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao Qcb3 QclS Qs5 QJ5 QSj QaEv QcQE Qan Qd3 QclW Qckw Qcjh.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Import QcD.
Theorem creation_child_return(Post:S->Prop)input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->YbX bs tx log bo arr floor ->wrapper_packet_origin start lower YaA after msg packet -> (forall z,reached YaA after(Yh guestFn_modify_state_commit)z ->YbF z log) ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Yl after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YF after frame ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->w2n packet+96<=w2n stop ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YD bs)+59<=w2n tx -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yl after msg 8=Word fence ->Yl after fence 152=Word(n2w 0) ->Yl after msg 24=Word(n2w 0) ->Yym after msg ->Yaw after ->Yqy after bs pl rows n bo arr tx log buf msg fence first ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->nonce_fee tx log fence after -> (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) -> (forall x y,Yj y=Yj x ->Post x ->Post y) -> (forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->Yaw x ->Yqy x bs pl rows n bo arr tx log buf msg fence first ->mapped h ->Yj h=Yj x ->table_heap_frame h t hp hp -> (forall k,List.In k Yium ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->Done t ->Post t) ->Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live(proj1(proj2 Ready))PostFrame(PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL&LB&BA&AX&AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->nonce_fee tx log fence x ->nonce_fee tx log fence y).
{ intros x y L Eq Dm B(F&St);exact(same_journal bs msg tx log fence first owns ltac:(lia)x y(proj1(proj1 L))Fence Eq Dm B F St). }
destruct(YfnQ after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same(YbJ _ _ _ _ At) (Qbj.reached_byte_order _ _ _ _ At)Initial).
+split;[exact(KeepFee after post Initial Same(YbJ _ _ _ _ At) (Qbj.reached_byte_order _ _ _ _ At)FeeA)|].
split.
2:{ split;[intros i _;unfold Yl;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(Yp4 post after w q Z(eq_sym Same) (eq_sym(YbJ _ _ _ _ At))(eq_sym(Qbj.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same(YbJ _ _ _ _ At) (Qbj.reached_byte_order _ _ _ _ At)Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
destruct Layout0 as(_&_&rec&NameRec&Gap).
destruct(YGj start depth(proj1 M0)RootDepth)as(_&current&NameCur&Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as<-.
assert(AtDepth:wrapper_packet_origin start lower Ya1 depth msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:Yqy depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w&kb&X&Old);exists w,kb,X.
exact(YAw after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia) (conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq))))Old). }
assert(Gf0:(forall w q,Yaz finish w q ->Yaz depth w q) /\ (live_child_cache finish/\transfer_fields finish msg tx fence frame owns) /\ nonce_fee tx log fence finish/\Yaw finish/\Yqy finish bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl finish msg i=Yl depth msg i) /\ forall a,Y9P tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish raised v frame(w2n rec)D)as Step.
rewrite<-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia)KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia)Room Span Cover _ _ _ _ _ BK KL(KeepFee after depth Initial Eq Dom Byte FeeA) (YIp after depth Eq Dom Byte Links)BagD(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial) (fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YF;now rewrite Gl0.
- unfold Yl;now rewrite Mem0.
- unfold Yl;now rewrite Mem0.
- unfold Yl;now rewrite Mem0.
- exact(YI9 after depth msg ltac:(unfold Yl;now rewrite Mem0)Placement). }
destruct Gf0 as(Back& (Gf&Ff) &FeeF&LinksF&BagF&BankF&BandF).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(YBm handler))as[Yes|No].
*destruct(Ycm _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(Yac _ _ _ D)).
assert(Saved:YfnP handler handler msg).
{ destruct SavedBank as(bank&Local&Cell);exists bank;split;[exact Local|].
change(Yl(Yj handler)msg 48=Word bank);rewrite Same.
change(Yl finish msg 48=Word bank);rewrite(BankF 48 ltac:(lia)).
unfold Yl;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp&os&fs&ws0&Ptr&Al&Max&_).
destruct(Yiuo start handler done lower frame msg _ hp M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed&Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF(path_mapped _ _ _ _ M AtHandler)Same Framed Keeps(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet M Base Up Sp AtHandler TimeH Rec L N Yes Handler(proj2(proj2 Current)))).
*assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:Yd9 frame)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd85 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact Active|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(YbJ _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(Yp4 depth after w q(Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(Yp4 post finish w q Z(eq_sym Same)_ _).
- rewrite Df,Dom;exact(eq_sym(YbJ _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbj.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity(Yl finish msg i);[unfold Yl;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold Yl;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(YbJ _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End QclX.
Module QclY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa4 Qbq QaR QaH Qb6 Qaz QJ Qab QN Qap Qj2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qha.
  Theorem YivM {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s -> (forall x y j,(exists pre,Qbq.driver_prefix s pre/\live_history Live s pre/\Yan Yar pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YE YR x=Some j ->lower<=clock y ->Live x -> (eval y Yar=Some(ValWord(n2w 0)) ->Result y) /\(Yan Yar y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(YaB YE driver s)as(k&W).
destruct(Yai8 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbq.driver_prefix s u ->live_history Live s u ->reached driver s Yb9 u ->(eval u Yar=Some(ValWord(n2w 0)) ->Result u) ->(Yan Yar u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YCv _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi0p Live s) (Yaxo s));[cbn[Yc9 Yar eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s(Yc9 s)eq_refl L0)].
Qed.
End QclY.
Module QclZ.
Import Qcd4 QcTK QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag QlE QQ QaH Qb5 Qab Qlr QcB Qnp QN Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq Qb6 QaR Qa4 QbT Qkr QaB Qaf Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QhU QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import QclY Qcd5 QcV QdE Qgj Qtc Qbpu Q6i QcR.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YeC,YaX(dec_clock x))=(None,a) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->evaluate(Ygg,ep)=(None,b) ->eval(YcU(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeN(strlit "go") (YeC,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeN(strlit "go") (QdE.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeN(strlit "go") (Ygg,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLt;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhf(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
  Definition terminal_sites(s:S)(Result:S->Prop):=forall pre a b ep,Qbq.driver_prefix s pre ->live_history G s pre ->Yan Yar pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->Yj a=Yj pre ->G a ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->evaluate(QdE.epilogue_call,a)=(None,ep) ->evaluate(YoT,ep)=(None,b) ->Result b.
Theorem ordinary_terminal(s t:S)rv(Result:S->Prop):mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s -> (forall x y,Yj y=Yj x ->Result x ->Result y) ->terminal_sites s Result ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init(Finish&Other)Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(YivM G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfe _ On0)as(w&_&_&Pos);lia. }
destruct(YiQg driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Sel&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:YdU G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
split.
+intro Off.
destruct(Yetv mid fin Done0 End)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above(Lf(dec_clock pre)pre eq_refl Before)Site Done0 Frame(Lf _ _ Frame Before)End Cut Epi Root).
*rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(Yfe _ On0)as(w&Test&NZ&_);rewrite Off in Test;injection Test as<-;contradiction NZ;reflexivity.
+destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
*intro On;destruct(Yfe _ On)as(w&Guard&Pos&_).
pose proof(Ycy(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YUb a out Body)as(op&Fetch).
assert(Origin:YdU G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(Yik0 s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Yfd a op/\Ycr a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGV a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(Yhr a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=Yku(dec_clock pre)out pc)in*.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,Yku.
do 3(rewrite Yh2s by discriminate).
rewrite(YfQ6(strlit "go")Yz eq_refl _ _ _ Body Logic.I).
unfold a;cbn[Ybj YaX set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yar=eval pre Yar)by(unfold Yar;cbn[eval];now rewrite Go).
destruct(Yfe _ On0)as(w&Test&NZ&_);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.
End QclZ.
Module Qcla.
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
Import list.
Import pan_commonProps.
Import QmC QWc QE4 Qas Qf1 Qvv Qat Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJ5 Qfp Q0s Qay QjE QcW8 QdE QcSO Qco Qdv Qckn QQ.
  Lemma YivN(a:S)bs pl rows n bo arr tx log buf msg fence first frames:w2n bs<=w2n(YD bs) ->w2n bs<=w2n log ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->Yqy a bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Low Before(Cache0&Loc&_&address&lo&prior&Min&R&Fl&Gap).
assert(Empty:YfZ bs pl rows n bo arr tx log buf msg fence first a[]).
{ split;[exact Cache0|split;[exact Loc|split]].
- intros _ w i C p r I;contradiction.
- exists address,lo,prior;split;[exact Min|split;[exact R|split;[exact Fl|]]].
intros hp q H Ready Reg b k c l[(Res&p&r&I&_)|Live]Seg;[contradiction|].
exact(Gap hp q H Ready Reg b k c l(or_intror Live)Seg). }
destruct Cache0 as(world&item&Gaps&Place&Cache&Group).
assert(Apart:YfYx world item bs).
{ pose proof(Ylq a world bs item Cache Place).
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Gaps p len Seg)as([L|L] &_);lia. }
exists world,(YD bs),(YnZ a[]).
refine(YCK a bs pl rows n bo arr tx log buf msg fence first[]world item _ Empty _ _ Before _).
- eexists;split;[exact Group|intros p r I;contradiction].
- eexists;split;[exact Group|intros p r I;contradiction].
- refine(YQo a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len T;specialize(Apart p len T);unfold YU in*;lia.
Qed.
Lemma YivO(a ep:S)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped a ->w2n bs<=w2n(YD bs) ->YbX bs tx log bo arr floor ->Yaw a ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdE.epilogue_call,a)=(None,ep) ->creation_restore_input bs pl rows n bo arr tx log buf msg fence first ep.
Proof.
intros M Low Bounds Links Head Run.
split;[exact(proj1(YiNa a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Head Run))|].
destruct(YivN a bs pl rows n bo arr tx log buf msg fence first frames Low ltac:(pose proof(proj1 Bounds);lia)Head)as(ws&kb&X&Bundle).
destruct(YYM bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(YiWm stamp a ep bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Pin)as Post.
exists ws,kb,X;exact(proj1(Y9l bs pl rows n bo arr tx log buf msg fence first ws kb X stamp ep Post)).
Qed.
End Qcla.
Module Qclb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ Qag QlE QQ QaH Qab Qlr QcB Qnp QN Qae Qbs Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import Qckt Qcks Qcko Qcla Qdv Qf1 QdE QxP QcSO QZ Qckn Qay.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaC QfJ Qui Qas Qdv QU0 QAJ Qa4 Qbq QaR QQ QaH QJ Qab Qb98 Qha QfY Qf1 Qnp QN Qae Qco QdE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb99 Qao QhQ Qlr QpV QZ Qq8 QcB.
Import QcSQ QbU QaC Qas QcSR Qfh QcST QcWW QzJ QcWZ QJ.
Section Driver.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data:=(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Geo:YbX bs tx log bo arr floor.
Lemma YivP(s t:S):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoT,s)=(None,t) ->Data s ->Data t.
Proof.
intros M Owned Room Run(Live&Reg&key&wide&Cell&Tables&Query);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoT=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(YoT,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YN0 _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- refine(YiuN _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t hp hp Heap _ Live).
intros k[<-|[<-|[<-|[<-|[]]]]];apply Keys;reflexivity.
- split.
+refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap _ _);apply Keys;reflexivity.
+exists key,wide;split;[unfold Yl;now rewrite Mem|split;[|exact Query]].
destruct Heap as[H T Align Size BG TG D B Older].
exact(YGl s t bs tx msg fence first _ _ wide Tables H T Align Size BG TG D B Older).
Qed.
Lemma YivQ(x ep:S)frames:mapped x ->Yaw x ->YfZ bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(QdE.epilogue_call,x)=(None,ep) ->Yl ep msg 32=Yl x msg 32.
Proof.
intros M Links H Run;pose proof Geo as Bounds.
destruct(YeYE x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory ep=memory x). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(YeY8 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YMT e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds Live W)as(_&_&High&_&Groups).
pose proof(Yf2A e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Live Groups 32 ltac:(lia))as K.
unfold Yl in K|-*.
rewrite(f_equal(@memory _ _)Fl:memory ep=memory last),K,(f_equal(@memory _ _)Fe:memory e=memory x);reflexivity.
Qed.
Lemma YivR(a ep:S)frames:mapped a ->w2n bs<=w2n(YD bs) ->Yaw a ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdE.epilogue_call,a)=(None,ep) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YzS a dir(w2n tx) ->YbE a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->install_key bs msg tx fence first a ->Data ep.
Proof.
intros M Low Links Storage Run Cover Room Keep RegA(key&wide&Cell&R&Q).
pose proof(YivQ a ep frames M Links Storage Run)as Eq.
assert(Reg:YbE ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
{ pose proof Storage as(_&_&_&address&lo&prior&Min&State&Floor&Gap).
assert(Active:Ykf a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p T;exact(N.le_trans _ _ _ Min(Floor p T))]. }
exact(YiNh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room M Links Geo Storage Run(YiNn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiNp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address M Links Geo Active(proj2 RegA)Keep))RegA). }
split;[exact(YivO a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Low Geo Links Storage Run)|].
split;[exact Reg|exists key,wide;split;[exact(eq_trans Eq Cell)|split;[|exact Q]]].
exact(proj2(proj2(YiNa a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Geo Links Storage Run))wide R).
Qed.
End Driver.
End Qclb.
Module Qclc.
Import QU QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QlE QQ QaH Qab Qlr QcB Qkq Qnp QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5 QdE.
Import QclZ Qclb Qckt Qcks Qcko QceP Qu4 QkO Qf1 QhQ QfY Qccz QKR Qas QaC QbU Qdv Qay QZ QbN.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbX bs tx log bo arr floor.
Lemma root_return_frame(s t:S):Yj t=Yj s ->Data s ->Data t.
Proof.
intros Frame(Pre&R&key&wide&Cell&T&Query).
split;[exact(YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold Yl;now rewrite(f_equal(@memory _ _)Frame:memory t=memory s)|].
exact(conj(YvG s t bs tx msg fence first wide Frame T)Query).
Qed.
Definition last_target(s:S):=forall pre a b ep,Qbq.driver_prefix s pre ->live_history G s pre ->Yan Yar pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->Yj a=Yj pre ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->evaluate(QdE.epilogue_call,a)=(None,ep) ->evaluate(YoT,ep)=(None,b) ->exists key,Yl s msg 32=panSem.Word key/\Yl pre msg 32=panSem.Word key.
Lemma terminal_from_heads(s:S):mapped s ->w2n bs<=w2n(YD bs) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(YivP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep b(YI _ _ _ _ Epi Ma)Owned Room Root _).
refine(YivR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo a ep((ev,rec)::tail)Ma Low(Ycc pre a Eq Caller) (Ygs bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))Epi Base Room(YwU pre a dir(w2n tx)Eq(Y7E _ _ _ _ _ Cover)) (proj1 Ga)_).
exists key,owns;split;[unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.
Theorem active_root_data(s t:S)rv:mapped s ->w2n bs<=w2n(YD bs) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv Data M Live Sites root_return_frame(terminal_from_heads s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End Qclc.
Module Qcld.
Import Qaa QN.
Import FrameIterationWork QJ.
Import Qhy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6L QbK QaG QQ QaH Qaz Qab Qlr QsB Qb6H QcB QN Qap Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 Qab Qao Qap Qaz Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5.
Import QclZ Qckt Qcks Qcko QceP QhQ QfY Qccz Qas Qdv QZ Qclc Qclb Qao QxP Qag.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbX bs tx log bo arr floor.
Theorem YivS(s t:S)rv:mapped s ->Data s ->(~YA2 s ->~YBJ s ->Data t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Data t.
Proof.
intros M Initial Sites Run.
pose proof(root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Geo)as Same.
destruct(YaB YE driver s)as(k&Work).
destruct(classic(YA2 s))as[Stopped|More].
{ destruct(proj2(YevT s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E Initial).
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
exact(Same fin t Back(YivP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep fin Me Owned Room Root(Same s ep E Initial))). }
destruct(classic(YBJ s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(Yevh s t rv k Data M Ready Run Work Same _ _ Initial)).
- intros x y Mx Root;exact(YivP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Pre&Re&key&wide&Cell&Tables&Query).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yux en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YiuN _ _ _ _ _ _ _ _ _ _ _ _ _ Geo en last hp hp Frame _ Pre).
intros name Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap name helpers _(Yns,en)(proj1 Me)_ _ _ Body);destruct Member as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity.
+split.
*refine(Yhr en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
*exists key,wide;split;[unfold Yl;rewrite Words by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);exact Cell|split;[|exact Query]].
destruct Frame as[H T Align Size BG TG X Y Older].
exact(YGl en last bs tx msg fence first _ _ wide Tables H T Align Size BG TG X Y Older).
Qed.
End Driver.
End Qcld.
Module Qcle.
Import Qf7 Qcaf.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcPg QjB QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcb3 QbU QaC Qcb4 Qig Qrr QoV Qq8 QoQ QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qdv Qan FrameIterationWork Qa4 QaR QQ QaH Qai QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN Qgu QG Qa3 Qay.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qbq Qac QT QnY QoI Qo1 Qrz Qjw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qccz QwE Qig.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqR QqI QqF QqG Qya Qd3 Qcd5 Qau Qyc Qcd3 QceP Qb6L Qb6H Qcg3 QoJ QYg Qnq Qckc Qcld Qclc Qckt QeP.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Local Abbreviation Data:=(YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->YgO start driver s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->w2n(YD bs)+64<=w2n arr+128 ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb9 x ->YbF x log) ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (~YA2 s ->~YBJ s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) -> (forall wide:word 64->N->Prop, (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) -> (YA2 s \/YBJ s ->Data s) ->Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YA2 s \/YBJ s))as[Early|Later].
{ refine(YivS bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map(Before Early)_ Run).
intros A B;exfalso;tauto. }
assert(A:~YA2 s)by tauto.
assert(B:~YBJ s)by tauto.
assert(BKey:w2n bs<=w2n(YD bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(YlI bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads Key Run Cut)as(Undo& (Tables&Reg) &Install).
exact(conj Undo(conj(conj(Yey t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.
End Qcle.
Module Qclf.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QbfY Qas QT QU QD4 Qdv QlD Qan Qah QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 Qj5 QY QN QG Qay QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qca7 Qcl2 Qkq QaC Qas QT QU Qdv QcGr QbU Qan Qah QQ QcGo Qac Qai QbR9 QcHU QJ QaV Qab QcH0 QcB Qj5 Qkf Qb4D QY QG Qay Qd3 QaM QdV QcU QGy Qbs.
Import Qckw QclO.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower(entry s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Qj5.wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->YbF entry log ->let call:=Yuw(strlit "increment_nonce")[Var Local(strlit "target")]in reached creation_body entry call s ->lower<=clock t ->YhoA s bs tx msg fence first owns ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(call,s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect(Lo&End&Hi&Tx&Lim)BK KL Origin Root Room Names call At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as<-.
destruct(Y6l s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcU.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
change(lower<=clock fin)in Time.
assert(Sub:forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size B;left;exact(Protect b size B)).
refine(YK4 _ _ _ fin(set_locals(locals s)fin)eq_refl _).
refine(Yiud bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide en fin v M Execute(conj Cold(conj Ren(YK4 _ _ _ s en eq_refl Fee)))_ Room _ ltac:(lia)_ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:Qj5.wrapper_packet_origin start lower(Yh guestFn_get_account)u msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)u z value key D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia)Room ltac:(intros;contradiction)Sub ltac:(intros;contradiction) (Arg key Addr)Operand Reg C)as(C1&R1&_).
refine(conj C1(conj R1(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr)Operand Reg Run ltac:(lia)Fees))).
destruct O as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
pose proof(evaluate_clock _ _ _ _ Ex)as Bound;change(clock ret<=clock o-1)in Bound.
refine(conj V(conj E(conj eq_refl(conj _(conj N(conj Hp Earlier))))));lia.
- intros u z value CAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(YmC creation_body entry _ u log(proj1 Me)ltac:(split;reflexivity)Inner Names)as N.
pose proof(proj1 Reg)as(h&os&fs&warmRows&Ptr&_).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ Me Inner) (Arg key Addr)Operand Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)N Reg(conj(proj1 C) (ex_intro _ h(conj Ptr(YQh u bs tx msg fence first wide fence h(proj1 Reg)Ptr(proj2 C)))))Run Fees))).
Qed.
End Qclf.
Module Qclg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QeF QaC QfJ Qbw QaD Qas QZ QT QU QPT Qb4C QbU QQ QxP QbR9 Qkm Qab Qaj Qb94 QcB Qkq Qkf QaQ QN Qau QaT QbC Qa0 QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Import HostMemory.
Import Qckw QcjV.
Theorem YivT(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YepM s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybq s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yec 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(Yec 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Yp5 in Tail;subst t.
destruct(Yl4 s mid 56 "addr" tx(Yq stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 56=Word(Yq stored)).
{ change(Yl(Yj en)tx 56=Word(Yq stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
destruct(YK4 _ _ _ s en Entry Links)as((L&J) &St).
apply(YK4 _ _ _ fin(empty_locals mid)Exit).
destruct(Yitb en fin bs tx msg fence first wide log(Some false)spec(Yq stored)key(n2w 1)value G Member ltac:(cbn;tauto)Cell Me Dst K V E ltac:(left;apply Base;left;left;right;auto)ltac:(left;apply Base;left;left;left;right;right;right;left;right;auto)J St)as(J1&St1).
split;[split;[|exact J1]|exact St1].
exact(Yf21 en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem YivU(en s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yhnh en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(Yhnl en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yl in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y6l s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygz s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YGl s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YepM call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yd3 call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(YK4 _ _ _ fin(set_locals(locals s)fin)eq_refl).
exact(YivT call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(YK4 _ _ _ s call eq_refl Links)).
Qed.
End Qclg.
Module Qclh.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgL Qas QT QU QD4 Qdv QcGj Qb3b QlD Qan QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 QDh Qj5 QN QG Qay QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl2 Qae QaC Qas QT QU Qdv QcH2 QcH1 QbU Qan QQ QcGo Qac Qai QbR9 QcHU QJ Qab QcH0 QDh QcGu QcB QcGp Qj5 QG Qay Qd3 QaM QdV QcU QGy Qbs Qclf Qclg Qckw Qcjh.
Theorem creation_prefix_fee input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->nonce_fee tx log fence entry ->nonce_fee tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Path Cut Frame reg Init(Fee&St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yho0 entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUx _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(Yhr entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj(proj1 Init)(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhog entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia)entry z(proj1 Init)ltac:(apply Included;left;right;auto)Data Dom Byte Fee St)as AtZFee.
pose proof(YivU entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(YK4 _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U P Nib Sponge Bl Arr Floor Included(conj Lo(conj End(conj Hi(conj Tx Lim))))BK KL Origin Root Room Names(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Inc Marked).
Qed.
End Qclh.
Module Qcli.
  Import QcZc QcZf Qss.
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
Import QT Qag Qf6 Qhy Qck Qaa QbK Qao QaG QbJ QaU QQ QdC QJ Qab Qmq Qfp Qs5 Qpf QsB QN QbAj Qk2 QAb.
Open Scope N_scope.
Import Qlf QjE Qau.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QKn Qa2 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis YigR:forall x y,Yj y=Yj x ->Step x ->Step y.
Hypothesis Yihm:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "journal_n"::strlit "ws"::YrY) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma YivV(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVu _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YigR z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yux st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(YigR u before Res).
refine(Yihm st u Mst D Byte _(fun a Bound=>Words a ltac:(lia)) (YigR z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|[<-|K]].
+exact(YbN(strlit "journal_n")_(YbK(strlit "journal_n")5)Yns ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+exact(YbN(strlit "ws")_(YbK(strlit "ws")5)Yns ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLn _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(YigR last t End).
refine(Yihm before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yj before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yj handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End Qcli.
Module Q1l.
  Import Qb3M Qck2 Qck4 QL9 QRs Q37 Qcgu QbC QaQ.
Import HostMemory.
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
Import QfJ Qb2 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qd6 QJ Qab QyO QcB Qat QaT Qae Qa0 Qco.
Import alignment.
Import QcjR Qab.
Import lemmas.
Import QEP QWk QL9 QRs Qng QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QcF Qaa Qao QQ QaH QfG QyC Qac QJ Qaj Qj5 Qfv QaQ QN Qae Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Import QcdQ Qat Qa0.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import Qcat QQ QU QaP QcjV Qa8 QRs Q37 QWk Q3B QcjW Qck4 Qck5 Qcjh QckK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[24;32;152;160].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yji:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=Yp6 s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns -> (forall a,YC fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yl;apply K;unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjh.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QWk.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(Q3B.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitc s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(QcjW.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yca(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(Qck4.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(Yits s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YXq s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yp6 en tx fence).
{ destruct St as(St&_);refine(YitZ s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YCn fin t tx log End Jf))|].
change((untouched_message msg) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikD e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yl;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(QckK.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
  Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yn s hp ->off<=168 ->~List.In off message_offsets -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End Q1l.
Module Qclj.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhx Qdp Qbl QT QU Qb4C QcF QQ Qac Qd6 QdK QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3o QcX Qb2 QT Qag Qan Qah QQ Qai Qaf QJ Qcv QaQ QN QG Qb3n Qhp QhG.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaC Qb2 Qas QZ QT QIq QHR QU Q0i QbU QaE QQ Qac Qd6 QJ QcB Qae Qa0.
Import alignment.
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
Import QaC Qas QZ QT QU Q0i Q1F QbU QaE QQ Qac Qd6 QJ Qab Qaj QcZo Q5S QcB Qkq QNX Qae Qbs QE7 Qww.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QaQ Qb2 QQ QN QT Qao QcB Qaj QbMg Qab QaV QcF QJ Qaf QY QfP QdK Qak Qac Qae Qad QU.
Import panProps.
Import Qcap QwE Qcf.
Import HostMemory.
Import QbMW Q2Q QcHH Qdv QbLe Qj5 Qai Qd6 QvW Qas QG.
Import QL9 QWk Q3B QcjW Qcat Qck5 Qcjh QwB QxJ QhV QcB QZI QcZo QcZp Qb3o Q7L Q1l Qyq QclL QclM QQR QclN Qd2 Qd3 Qay QcGr.
Section Words.
Context {Yji:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg tx log fence:word 64)(s:T):=YeG tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yt7 s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qd2.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(KeyOwn:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbD getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YepL getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEX YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkG x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YEO x z a v(proj1 Mx));[|exact Ev].
apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yh2 child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yrx child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YD bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbF en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(YnC en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbF u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzs en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(YyN en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Ywz tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Ywz,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y15 en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeZ(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall u,reached move en commit u ->YbF u log) ->YbX bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YQq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YO7 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YLr en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(YivJ en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Words.
End Qclj.
Module Qclk.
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
Import QcD Qfg Qab Q4g QN Qau Qa8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qhc QnI.
Import Qbs QRa.
Lemma YivW(s t:S)bs hp top w item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yaz s w item ->Ych s w bs ->forall v q,Yaz t v q ->Yaz s v q.
Proof.
intros Frame End Key L P v q Q.
destruct(live_placed_at_open s t bs hp top w item Frame End Key L P)as(Z&_).
destruct(live_cache_unique t v q w item Q Z)as(-> & ->);exact L.
Qed.
End Qclk.
Module Qcll.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QIS QJk QG Qbg QaH QXB QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcB Qbs QaG Qcd QaM QY Qab Qaj QaV QJ Qaf QG QN QT Qae Qai Qao QaH Qat.
Import Q1U QbS QOn QclW Qckw QGy QQN Qb1J QRa Qyc QwE QaE Qaa.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Lemma unique_prepared_driver(sys s t:S):code sys=Yi ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YCk)prepared=true)by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in*;set(outside:=outside_driver)in*;set(root:=prepared)in*;set(p:=driver)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside q)) (outside_names YCk)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZJ mark outside Closed root sys p s(YVJ mark outside Closed root sys p s C Safe A Live)Hit C p t(YVJ mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import QcD Qclk.
Section Origin.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->w2n log+YP<=w2n tx ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->exists launch en mid rv,reached prepared post Yce launch/\ lower<=clock launch/\Yj en=Yj launch/\ reached prepared post(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ lower<=clock mid/\Yj head=Yj mid/\YfnF en frame/\ live en/\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L(Fee&Fields&Words&Back&Band)At.
destruct(Ycm _ _ _ U P)as(Up&Sp).
pose proof(YfnH input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)D)as Step.
rewrite<-Init in Step.
destruct(Step Up Sp Root Cut Active(proj1 L)Packet Room Run)as(launch&en&mid&rv&actual&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
assert(Code:code start=Yi)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual(YJ _ _ Code _ _ Root)At(reached_trans _ _ _ _ _ _ Visit Head))as ->.
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as To.
pose proof(YaP _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _(conj In _))).
{ pose proof(Y6u _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj(N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg&Cold&Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL) (process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(YK4 _ _ _ launch en In _).
exact(QclO.fee_rows_growth post launch bs tx log msg fence first wide h h(proj1 Reg)Fence HF Below ltac:(now rewrite(proj1 Cells))Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v&q&_&Place&L0&_).
pose proof(proj1 Reg)as(g&_&_&_&Hp&_&_&B&F&M&J&End&_).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
exact(YivW post launch bs h h v q HF ltac:(lia)ltac:(now rewrite(proj1 Cells))L0 Place w item(Yp4 en launch w item Live(f_equal Yx(eq_sym In)) (f_equal memaddrs(eq_sym In))(f_equal be(eq_sym In)))). }
intros a W;rewrite<-(Band a W);destruct W as(_&_&b&len&O&C);exact(Older b len a O C). }
intros i Fit;rewrite<-(Words i Fit).
pose proof(proj1 Reg)as(hp&_&_&_&_&_&_&_&_&Fm&Mf&_).
unfold Yl;apply(Older _ _ _ Fence);unfold YC.
rewrite Yo by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.
End Qcll.
Module Qclm.
  Import QVH QWR Qhx.
Import QaC Qas Qay.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QvW QGy QwE Qcar Qdv Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa2 QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QKn QUE Qd7 QJ QaV Qab Qaj QO1 QcB QOn Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QdC QX6 Qao.
Import alignment.
Import Qcb3 QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB QhV Qbn8 Qxj QclO Qcli Q1l Qclj.
Import Qaf QjX QfZ QVs QdK Qcll QclW Qckw QOn Qyq.
Section Words.
Context {Yji:MessageWords}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygxb input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrt ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhR,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YD bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(YkX _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YrY)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qd3 Qan.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Qj5.wrapper_packet_origin start cut prepared post msg packet -> (forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->YbF q log) ->reached QG.entry_call start prepared post ->reached prepared post Yce x ->cut<=clock x ->Yj en=Yj x ->reached prepared post(Yh guestFn_frame_start)en ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->cut<=clock mid ->Yj head=Yj mid ->YfnF en child ->Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->Live head/\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(Ykt en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeDj en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YrY)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(YivV Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qj5.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcar.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yihb input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YihI Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:Qyq.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qclm.
Module Qcln.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QJk Qbg QaH QXB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcB Qbs QaM Qab QJ QN QT Qao QaH.
Import QclW Qckw QGy QQN QRa Qyc QwE.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qfv Qbo5 QhS QXB.
Lemma YivX(sys post:S):code sys=Yi ->reached YaA sys prepared post ->evaluate(preparation,sys)=(None,post).
Proof.
intros C Path.
destruct(YgzM sys post C Path)as(mid&Run).
enough(post=mid)as ->by exact Run.
assert(Other:reached YaA sys prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))sys prepared mid).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct prepared_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated YbNS Y4c q))(outside_names YCk)YaA=true)by(vm_compute;reflexivity).
assert(Hit:YbNS prepared=true)by reflexivity.
set(mark:=YbNS)in*;set(outside:=Y4c)in*;set(root:=YaA)in*;set(p:=prepared)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside q)) (outside_names YCk)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZJ mark outside Closed root sys p post(YVJ mark outside Closed root sys p post C Safe Path Live)Hit C p mid(YVJ mark outside Closed root sys p mid C Safe Other Live)Hit)).
Qed.
End Qcln.
Module Qclo.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV9 QaEl Qu2 Qbc QcZ Qdg Qdu QbD QWM Qca Qao Qd5 QaI Qam QZ QU Qck Qag QJ Qaf Qac QQ QN QT Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qaqr Qacu Qaa QaG Qacv QdM QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfG Q2o QZT Qfa Qao QQ QT QN QJ QU QZ Qab QF5 QxB QaH Qdg Qaf Qu2 Qag Qck Qac Qaa QcF Q1K.
Open Scope N_scope.
Import QaG QBa QfG Qao QbK Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV9 QaEl Qu2 Qbc QcZ Qdg Qdu QbD QWM Qca Qao Qd5 QaI Qam QZ QU Qck Qag QJ Qaf Qac QQ QN QT Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qaqr QaG Qacv QdM QbM QaH Q2o Qfa Qacu Qcjd Qcjf QxB QlD Qc2 Qab Qj5 QSN Qcb3 QVH QWR Qhx Qcax Qcay Qas QSX QXN QfG Qaa QcF QVh Qu2 Qck Qak Qag QEP QJ QbD Qca QGy QwE Qcar QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QU QaG QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 Qfv QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qao Qj5 QSN QVH QWR Qhx Qas QSX QXN QfG Qaa QcF QVh Qu2 Qck Qak Qag QEP QJ QbD Qca QGy QwE QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QU QaG QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 Qfv QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qao QVH QWR Qhx Qas QSX QXN QfG Qaa QcF QVh Qu2 Qck Qak Qag QEP QJ QbD Qca QGy QwE QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QU QaG QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 Qfv QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qao QckV Qdg.
Open Scope N_scope.
Import Qcjg QcjR Qcjh Q2o.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->Qacu.word_locals s ->word_value e=true ->evaluate(Store(YfH(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yo by lia;reflexivity).
destruct(YNp _ e s t None(ev+n2w off)%w 8(YdJ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9X s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold YmA;rewrite Addr;rewrite Yo by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yd9 ev ->YH ev ->w2n msg+176<=scratchStart ->link_field ev a -> (forall p s,reached Ya1 en p s ->Qacu.word_locals s) ->YdyB en a ->evaluate(Ya1,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Ynp F a(memory en a)).
assert(Plan:Yej Ya1 en P Ya1).
{ refine(YzC Ya1 en P(Yx2 a(memory en a))Y1n YbR7 _ _ Ya1 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y1n in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD no_reads YhH p Pure s z outcome(proj1 Ms)Eval).
+apply YbR6 in Stores;unfold P,Ynp in*.
pose proof(proj2(Yai _ _(proj1 active_writer_table)Ya1 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YLX _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ybp0 en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ye4 s ev 72 w Current Slot Read)as Value.
destruct(YbQ s z _ _ _ _(Ybg s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YwQ in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ynp in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD _ YhH(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qclo.
Module Qclp.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import QZ QT Qag Qca QcQ Qcf Qd5 QdZ QjT QiS Qaa Qjf QaG Qah Qn3 Qg1 QmG Qol QbJ QaU QQ QbM QaH Ql2 Qac Qai Qbm QfZ Qm3 Qjz QdC Qnr Qd7 Qjr Qaf Qfa QJ Qab QgH Qcd QY QN QG QjX Qnw Qk2 QfN Qis Qak QaA QuW Qiu QcT8 QcT7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbBj QbBq QbWc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YivY input ctxt s0 k cut x en r fin ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yh7 start cut ->Yii start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->YfGB ev a ->w2n ev<=w2n a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQ4 input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
destruct(Yl en ev 112)as[msg]eqn:Ptr;destruct(classic(YiQ en msg))as[Quiet|Busy].
- exact(YgLg input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiQ6 input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhw en ev(rec+n2w 16)%w).
{ apply(Yuy x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(YdyH start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->Yeq(w2n w)(globals en) ->YxF en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfRY input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yeq(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGR input ctxt s0 k site y args ls rt ev a o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y37 a Above)Eval Good).
Qed.
  Theorem YivZ input ctxt s0 k lower(x y:state 64 HostMemory.HostMemory)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1+1) ->Yh7 start(lower+1) ->Yii start(lower+1) ->reached QG.entry_call start Yce x ->YF x ev ->lower+1<=clock y ->evaluate(Qcd.start_call,x)=(None,y) ->forall i,List.In i[16;112;168;176] ->Yl y ev i=Yl x ev i.
Proof.
intros D start U P Setters Auth Sites At E Time Call i Ii.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YYr input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:Yd9 ev)by(apply Ylw;rewrite<-(proj2 Mx);apply(Ycn x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
assert(Wide:w2n ev+280<=18446744073709551616)by(destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;lia).
assert(Ib:i<=232)by(cbn in Ii;intuition lia).
set(a:=(ev+n2w i)%w).
assert(Outside:Ye9 ev rec a).
{ split;[intros j K Eq;unfold a in Eq;apply(f_equal w2n)in Eq;cbn in K,Ii;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;unfold a in Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
change(memory y a=memory x a).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(YerG _ _ _ _ _ Call)).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
change(memory last a=memory en a).
destruct(classic(Ykt x ev))as[Q|B].
+exact(proj2(Yd8m en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Yce x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya8 _ _ _ _ _ _ _ _ Sub Body Do)as T.
assert(Hi:w2n ev<=w2n a)by(unfold a;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
refine(YivY input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur(QY.reached_trans _ _ _ _ _ _ At(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(Y2U en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qclp.
Module Qclq.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import QIS QJk QG QaH Qcx QhD QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcB Qbs QawL QaG Qcd QaM QY Qab QJ Qaf QG QQ QN QT Qah Qai Qao QaH Qac Qg1.
Import QclW Qckw QGy QQN Qb1J QRa Qyc QwE Qaa.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QhS.
Import QaD Qak Qcln Qcll QclU QcO QfG Qbk Qcx QhD Qfv.
Import panLang.
Local Opaque evaluate Yi guestAst.
Theorem Yiva input ctxt s0 k lower(post last head finish:S)child out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared post ->YF post child ->evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->exists x y,reached QG.entry_call start Yce x/\YF x child/\ evaluate(Qcd.start_call,x)=(None,y) /\Yj head=Yj y/\lower+1<=clock y/\ (forall i,List.In i[16;112;168;176] ->Yl x child i=Yl post child i).
Proof.
intros D start U P Root Active Run Visit DriveRun Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YivL _ _ _(YJ _ _(proj1 Mp)_ _ Visit)DriveRun)as Time.
pose proof(Y6u _ _ _ _ Visit)as Top.
destruct(Yhd _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)as(s&t&Path&To&_&Actual).
pose proof(path_mapped _ _ _ _ Mp To)as Ms.
destruct(YaE Qcd.start_call YpM s t _ eq_refl Actual)as(next&Call&Tail).
assert(Step:reached Yce s YpM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&out0&last0&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(unique_prepared_driver post head actual(proj1 Mp)Visit(reached_trans _ _ _ _ _ _ To Rhead))as Heq.
assert(T:lower+1<=clock next).
{ rewrite Heq in Time;change(clock finish+2<=clock next-1)in Time;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root To)as RX.
destruct(YeFZ input ctxt s0 k lower post s D U P Root ltac:(lia)Path)as(Gl&_).
assert(A:YF s child)by(unfold YF;now rewrite Gl).
exists s,next;refine(conj RX(conj A(conj Call(conj _(conj T _))))).
- rewrite Heq;reflexivity.
- destruct(YYr input ctxt s0 k lower s child D U P RX ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia)A)as(rec&Fr&Cur&Low&Gap).
rewrite Gl in Cur.
destruct(YfM _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YWh post atmark rec(proj1 Mp)Cur Prefix)as(_&Words).
intros i I;unfold Yl;rewrite<-(f_equal fst Data:memory atmark=memory s);apply Words.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
End Qclq.
Module Qclr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qbc Qu2 QZ QT Qag Qca QU QxB QbQP Qrj Q2o Qaqr QV9 QOq Qd5 Qaw QcF Qck Qaa QbK Qao QaI Qam Q0y QbA QaG Qah QaJ QaP Qacu QQ QaH QWM Qacv Qdg QakR QfG QbAq QdM Qac Qai Qaz Qbm QSw QhA Qmy Qaf Qfa Qaq QJ QaV QbD Qaj Qiu Qcjh QcSk QcSl QcT9 Qdu QaEl Q1z QcZ QlB QY QN Q1K QkG QG Qap Qc2 Qak Qcs.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->Qacu.word_locals s ->word_value e=true ->evaluate(Store(YfH(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yo by lia;reflexivity).
destruct(YNp _ e s t None(ev+n2w off)%w 8(YdJ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9X s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold YmA;rewrite Addr;rewrite Yo by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yd9 ev ->YH ev ->w2n msg+176<=scratchStart ->link_field ev a -> (forall p s,reached Ya1 en p s ->Qacu.word_locals s) ->YdyB en a ->evaluate(Ya1,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Ynp F a(memory en a)).
assert(Plan:Yej Ya1 en P Ya1).
{ refine(YzC Ya1 en P(Yx2 a(memory en a))Y1n YbR7 _ _ Ya1 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y1n in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD no_reads YhH p Pure s z outcome(proj1 Ms)Eval).
+apply YbR6 in Stores;unfold P,Ynp in*.
pose proof(proj2(Yai _ _(proj1 active_writer_table)Ya1 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YLX _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ybp0 en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ye4 s ev 72 w Current Slot Read)as Value.
destruct(YbQ s z _ _ _ _(Ybg s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YwQ in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ynp in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD _ YhH(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
  Theorem Yivb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiP2 start lower ->forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya1 en ->Yx en=Yx s ->evaluate(Ya1,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->forall a,link_field ev a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Raw prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(Yay _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd7n input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yl en ev 112=panSem.Word msg)by(unfold Yl in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yd9 ev)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
assert(Auth:forall cell,cell=(ev+n2w 112)%w \/link_field ev cell ->YfA0 en msg cell).
{ intros cell Choice te count Te Cnt Pos entry Deleg site s f args b ls rt Hits Here Class Enter.
assert(Off:exists i,List.In i[16;112;168;176] /\cell=(ev+n2w i)%w)by(destruct Choice as[->|F];[exists 112;split;[cbn;auto|reflexivity]|exact(link_field_offset _ _ F)]).
destruct Off as(i&Off& ->).
assert(Roof:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YfVh YcA entry b _ _(YbD _ _ _ _ _ _ _ _ _ Hits Here Enter)).
refine(YiP1 input ctxt s0 k en entry ev msg _ D(Raw prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut))))Hit Deleg(preparation_depth_arenas start prep en lower M(Yac _ _ _ D)U P Site Time Same)A(proj1 Fr)Cells V Ext _ _ _).
- rewrite Yo by(cbn in Off;intuition lia);pose proof(proj1 Fr);lia.
- apply(Yg3M start en rec _(proj1 M)Hit);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yo by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia. }
assert(Init:Qacu.word_locals start).
{ change(Qacu.word_locals s0);eapply Yf9u;[exact D|apply Yd9O]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);rewrite Yo by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya1 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->Yft b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfA1 input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yo by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(Yd9V QG.entry_call start p x(proj1 M)eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YEv in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(YhE body(set_locals ls(dec_clock x))a(YJ _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(YJ _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaM,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya1 en YaM entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yl x ev 112=panSem.Word msg).
{ apply(Ybp7 en x ev msg site args C V);try assumption.
apply(Ybp9 en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Yddm start prep en entry lower ev rec a M(Yac _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiP8 _ _ _ _ _ _ _ _ Run R Body);lia).
exact(Yf9w input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(Ybqs entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd5t input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
Theorem Yivc input ctxt s0 k lower(p s:state 64 HostMemory.HostMemory)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->reached QG.entry_call start preparation p ->opened_child_layout p ev ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->forall i,List.In i[16;112;168;176] ->Yl s ev i=Yl p ev i.
Proof.
intros D start U P Setters Auth Site Lay Run Cut i I.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
destruct(YaB YE preparation p)as(work&W).
destruct(YCC p s work(proj1 Mp)Run W)as[(Same&_)|(depth&fin&v&j&_&Entry&Body&_&Same&_&_&To)].
- unfold Yl;now rewrite(f_equal fst Same:memory s=memory p).
- destruct Lay as(Fr&Act&rec&Cur&Gap).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yivb input ctxt s0 k lower D U P Setters(proj2 Auth)p depth fin ev rec v Site Act Cur Fr Gap To Entry Body ltac:(lia) (ev+n2w i)%w(ex_intro _ i(conj I eq_refl)))as Keep.
unfold Yl;rewrite(f_equal fst Same:memory s=memory fin),Keep;now rewrite(f_equal fst Entry:memory depth=memory p).
Qed.
  Theorem Yivd input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yf9o start lower.
Proof.
intros D start U P Setters(_&Ret).
exact(YiQB input ctxt s0 k lower D U P Setters(YiQD input ctxt s0 k lower _(fun ev a H=>or_introl H)D(YiQE input ctxt s0 k lower D U P Ret))).
Qed.
End Qclr.
Module Qcls.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import QIS QJk QG QaH QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcB Qbs QaG Qcd QaM QY Qab QJ Qaf QG QQ QN QT Qah Qai Qao QaH Qac.
Import QbS QclW Qckw QGy QQN Qb1J QRa Qyc QwE.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QhS.
Import Qcln Qcll QclU Qclp QcO QfG QcH8 Qag Qb0 Qbo5 Qfv.
Import panLang.
Local Opaque evaluate Yi guestAst.
Import Qclq Qck QcH8 QbKQ QZ QcO Qclr QuW Qfa.
Theorem Yive input ctxt s0 k lower(p post last head finish:S)child out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->reached QG.entry_call start YaA p ->opened_child_layout p child ->Yl p child 112=panSem.Word msg ->Ybh p child msg ->reached YaA p prepared post ->YF post child ->evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl p msg i) ->YF head child/\Yl head child 112=panSem.Word msg/\Ybh head child msg/\ Yl head child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Seeds Rp Layout Link Links To Active Run Visit Drive Cut Words.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rp To)as Root.
pose proof(YivX p post(YJ _ _(proj1 M)_ _ Rp)To)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Rp(Yrl p))as Site.
destruct(Ycm _ _ _ U P)as(Up&Sp).
destruct(Seeds lower(N.le_refl _))as(Setters&Auth&Busy&_).
destruct(Seeds(lower+1)ltac:(lia))as(_&Auth1&_).
pose proof(YivL _ _ _(YJ _ _(YJ _ _(proj1 M)_ _ Root)_ _ Visit)Drive)as T.
pose proof(Y6u _ _ _ _ Visit)as T0.
pose proof(Yivc input ctxt s0 k lower p post child D Up Sp(YiC _ _ Setters)Auth Site Layout Prep ltac:(lia))as Prepared.
pose proof(Yhos input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
destruct(Yiva input ctxt s0 k lower post last head finish child out D Up Sp Root Active Run Visit Drive Cut)as(x&y&RX&ActiveX&StartRun&Head&Time&Snapped).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YivZ input ctxt s0 k lower x y child D Up Sp(YiC _ _(YiC _ _ Setters))Auth1(Y4Y start lower(lower+1)ltac:(lia)Busy)RX ActiveX Time StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yl head child i=Yl p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yl;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yap _ _(proj1 active_writer_table)(Qcd.start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A&B);unfold Ybh in*.
change(theWord(Yl p child 168)=theWord(Yl p msg 152))in A;change(theWord(Yl p child 176)=theWord(Yl p msg 160))in B.
change(theWord(Yl head child 168)=theWord(Yl head msg 152) /\theWord(Yl head child 176)=theWord(Yl head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End Qcls.
Module Qclt.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaC QZ Qdv Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcTj QfY QJ5 Qai QJ QaH QG QY QaQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QcO QbS QGy QwE Qqs Qfh Qnq QRs QaG Qa3 Qay.
Import QclV Qfv Qb6H Qb6L QO1 Qcb3.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qckw QclW Qclm Qcll QbU Qas Qj5 Qan Qd3 Q1l Qcls QbKQ QclF QfG Qb1J Qao QU.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head -> (~YA2 head ->~YBJ head ->YzS head dir(w2n tx) /\YLF head dir).
Theorem creation_launch_with_layout input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->wrapper_packet_origin start lower YaA after msg packet -> (forall p q,reached YaA after p q ->YbF q log) ->reached QG.entry_call start YaA after ->lower<=clock last ->opened_child_layout after frame ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->Yl after frame 112=Word msg ->Y7 after bs tx msg fence first wide ->creation_launch_layout ->creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&_).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=Yl after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i(proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ To R))Rp PX Tx In At Ev T H Geometry Initial Fields(conj Fee(conj St K)))as(_&F&S0&WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit&Cache).
refine(conj Limit(conj Cache _)).
destruct(Ycm _ _ _ U P)as(Up&Sp1).
pose proof(Yive input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite<-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(Yiv4 input ctxt s0 k lower after frame msg D)as Links.
rewrite<-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _(YfnJ after bs tx msg fence first wide Tables)).
- pose proof(Y6u _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp&_&_&_&_&_&High&_&_&_&Mf&End&_).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.
End Qclt.
Module Qclu.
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
Import QdB Qb2 QkK Qel Qln QQ Qat Qau Qae Qa8.
Open Scope N_scope.
Import Qvz Qbs.
Import QxT QlL Qms.
  Lemma Yivf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet stop area:mapped s ->YgD s bs pl rows n bo arr tx log buf ws dir floor fence ->YdG s dir(Yc2 area tx) ->w2n tx<=w2n packet ->table_heap_frame s t packet stop ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YdG t dir(Yc2 area tx).
Proof.
intros M(hp&parts&records&zones&D& (old&fresh&B&T&G&_) &Ix&_) (h&ps&rs&zs&Alt&Within)Tx[H P Al Span Bl Tr Dom Byte Older]Ac Id.
destruct(Ix hp old fresh(proj1 D)B T G)as(index&Name&_&_&Ready&_).
assert(hp=packet)by(pose proof(proj1 D)as A;unfold Yn in A,H;rewrite H in A;now injection A).
assert(h=packet)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A).
subst hp h.
pose proof Within as(Pieces&Index&_).
assert(Keep:forall b len,YeK s packet dir ps rs zs b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len I a W;apply Older;unfold YC in W;pose proof(proj1(Pieces b len I));lia. }
assert(New:YaD t stop index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t packet stop _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg Inside;apply Older;unfold YC in Inside.
pose proof(proj1(Index index Name(conj Base(conj W(conj Wide Live)))b len Seg));lia. }
exists stop,ps,rs,zs;split.
- exact(Yp8 s t packet stop dir ps ps rs zs Alt M Dom Byte P(proj1 Span) (or_introl eq_refl)Ac Keep).
- exact(YhZS s t packet stop dir ps ps rs zs _ index Alt Within Keep Name Id Ready New).
Qed.
End Qclu.
Module Qclv.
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
Import QdB Qel Qln Qat Qau Qae Qa8.
Open Scope N_scope.
Import Qfh Qbs.
Import HostMemory.
Import Qdv QaE QaC Qbs Qfh Qel Qeu Ql5 QcA Qcy Qfr Qg8 Qau Qln QaK Qbh QdB Qa8 QjC QIN Qbl Qa0.
  Definition frozen_piece(s:state 64 HostMemory.HostMemory)dir parts records zones index(b:word 64)len:=exists hp,Yn s hp/\(YeK s hp dir parts records zones b len \/YV index b len).
Import QlL Qms.
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(p:state 64 HostMemory.HostMemory)area:YbX bs tx log bo arr floor ->registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YbI p msg ->YdG p dir(Yc2 area tx) ->exists parts records zones index,YrD p dir(w2n tx)parts records zones index/\ (forall b len,frozen_piece p dir parts records zones index b len ->area b len) /\ (forall hp old fresh warm,Yn p hp ->List.Forall2(YaV p bs)(block_rows++[YaJ])old ->List.Forall2(YaV p tx)tx_rows fresh ->List.Forall2(YaV p msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybi p hp r ->forall b len c k,frozen_piece p dir parts records zones index b len ->YV r c k ->YU b len c k) /\ forall b len,frozen_piece p dir parts records zones index b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n tx) /\w2n log+YP<=w2n b.
Proof.
intros(_&LogBo&BoArr&ArrTx&Lo) (Runtime&Packet)IndexMsg(top&more&others&zs&Alt&Pieces&Idx&_).
destruct Packet as(hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pack&Warm) &IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
pose proof(YhZq p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(Origin:forall b len,YeK p hp dir parts rs zones b len ->YeK p hp dir more others zs b len).
{ intros b len P.
apply(YwP p p hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:Yw3 dir rs zones floor).
{ destruct Floor as(L&R&Z);split;[exact L|split];[intros ad[A _];exact(R ad A)|intros ad k b len[A _];exact(Z ad k b len A)]. }
assert(ReadIx:Ybi p hp index)by exact(YaQ _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
{ intros b len(h&Ptr&R).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct R as[I|I];[exact(proj2(Pieces b len(Origin b len I)))|exact(proj2(Idx index Name Ready b len I))]. }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k(h1&Ptr1&Piece)Seg.
unfold Yn in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as<-;injection Ptr1 as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaV p base)specs xs ->List.Forall2(YaV p base)specs ys ->List.In x xs ->exists y,List.In y ys/\Yq y=Yq x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaV in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:YuV parts records zones r ->YeK p hp dir parts rs zones b len ->YU b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov&Recs&Zs).
exact(YCT p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A))b len P). }
apply List.in_app_or in In as[In|In].
+assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\Yq y=Yq r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(Ya9 p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:YU c k b len)by(unfold YU in*;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+destruct Piece as[P|P].
*apply TablePiece;[|exact P].
destruct Warm as(_&warm&Wr&All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y&Iy&Ey).
destruct(All y Iy)as(Ry&Sy).
rewrite(Ya9 p hp hp r y R Ry(eq_sym Ey));exact Sy.
*exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len(h1&Ptr1&Piece).
unfold Yn in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as<-.
destruct Piece as[P|P].
+pose proof(Yn1 p hp dir parts rs zones Meet b len P).
pose proof(proj1(Pieces b len(Origin b len P))).
pose proof(Yvw p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+assert(Wide:24<=len).
{ destruct ReadIx as(_&_&Wd& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);clear -P Wd Min.
unfold YV,YIm,Ytg in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yc5,Qau.table_stride in*;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(YnV p hp index b len ReadIx P).
lia.
Qed.
End Qclv.
Module Qclw.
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
Import QdB Qb2 Qln Qau Qae Qa8.
Open Scope N_scope.
Import Qfh Qbs.
Import HostMemory.
Import Qdv QaE QbU QaC QaQ QSa Qbs Qfh QcA Qau Qln Qbh QdB Qa8 Qbl Qa0.
Import Qclv QHq Qdl QbC Qdi.
Import ListNotations.
Import QlL Qms.
Theorem Yivg(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first hp stop(owns:word 64->N->Prop)area:Yfnc s bs pl rows n bo arr tx log buf ws dir floor fence ->YN8 s msg fence first ->YbX bs tx log bo arr floor ->YaW s bs tx msg fence first owns ->table_heap_frame s t hp stop ->w2n hp+96<=w2n stop -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YdG t dir(Yc2 area tx) ->exists parts records zones index,YrD t dir(w2n tx)parts records zones index/\ let piece:=frozen_piece t dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) /\ (forall b len,piece b len ->area b len) /\ YaW s bs tx msg fence first(fun b len=>owns b len \/piece b len) /\ Y7 t bs tx msg fence first(Yaj(fun b len=>owns b len \/piece b len)hp stop).
Proof.
intros Seed Warmed Bounds0 Tables Frame Room Keys Limit.
pose proof Frame as[Ptr Stop Al Span BG TG Dom Byte Keep].
pose proof(YcyT s t bs tx msg fence first hp stop owns Tables Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep)as After.
destruct(Seed t hp stop msg first _ Warmed Frame Keys(YAs _ _ _ _ _ _ _ After) (or_intror(conj eq_refl eq_refl)))as(Scan&Index&_).
destruct(scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor hp _ msg fence first _ t area Bounds0 Scan Index Limit)as(parts&records&zones&index&Frozen&Safe&Clear&SpanR).
exists parts,records,zones,index;split;[exact Frozen|intro piece].
split;[intros b len R;destruct(SpanR b len R)as((_&_&L) &E);auto|].
split;[exact Safe|].
assert(New:YaW s bs tx msg fence first(fun b len=>owns b len \/piece b len)).
{ destruct Tables as(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|R];[exact(Bounds b len I)|destruct(SpanR b len R)as((L&W&E) &_);lia]]].
assert(B:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(T:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(W:List.Forall2(YaV t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
destruct(Ycxx s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G&_).
rewrite app_nil_r in G;split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(Ready&Away);split;[exact Ready|].
intros b len c k[O|R]Seg;[exact(Away b len c k O Seg)|].
exact(Clear stop old fresh warm Stop B T W r I(YaQ _ _ _(proj1(proj1 G r I)))b len c k R Seg). }
split;[exact New|].
apply YAs.
exact(YcyT s t bs tx msg fence first hp stop _ New Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep).
Qed.
End Qclw.
Module Qclx.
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
Import QdB Qb2 Qln QQ Qat Qau Qae Qa8.
Open Scope N_scope.
Import Qfh Qbs.
Import HostMemory.
Import QaE QaQ Qbs Qfh Qau Qln QdB Qa8.
Import Qclv.
Import ListNotations.
Import Qbv Qba Qbj Qag QQ0 QJ Qcl7.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition no_builder_init(f:mlstring):bool:=(YeX4 f&&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qag.entry_ok(strlit "bal_accounts")no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example YUh:List.forallb(Qag.entry_ok(Yag false)no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key(strlit "bal_accounts")no_builder_init Qbv.YdR=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key(Yag false)no_builder_init Qbv.YdR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yivh(route t:S)q bs tx log msg fence first packet stop(owns:word 64->N->Prop)dir parts records zones index:mapped route ->reached Qbv.YdR route q t ->Yn route stop ->w2n packet<=w2n stop ->YrD route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->Y7 t bs tx msg fence first owns -> (forall a,Y9P tx log owns a ->memory t a=memory route a) ->YrD t dir(w2n tx)parts records zones index.
Proof.
intros M Path H Room Frozen piece Span Sub Packet(hp&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits)Keep.
refine(YOy route t dir _ _ _ _ _ stop hp Frozen M H P ltac:(pose proof(Fits _ _ Packet);lia) (YbJ _ _ _ _ Path) (Qbj.reached_byte_order _ _ _ _ Path) (proj2(Yai _ _ account_names_closed _ _ _ _(proj1 M)account_names_route Path)) (proj2(Yai _ _ YUh _ _ _ _(proj1 M)index_names_route Path))_).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo&Hi);unfold YC in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Qclx.
Module Qcly.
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
Import QdB Qln QQ Qat Qau Qae Qa8.
Open Scope N_scope.
Import Qfh Qbs.
Import HostMemory.
Import QaE QbU QaQ Qbs Qfh Qau Qln QdB Qa8.
Import Qclv.
Import ListNotations.
Import Qbv QJ.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclx Qnq QcD QeP.
  Theorem Yivi(route head:S)q(bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop)dir parts records zones index:mapped route ->reached Qbv.YdR route q head ->Yn route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->YrD route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->Y7 head bs tx msg fence first owns -> (forall b len,piece b len ->forall a,YC b len a ->memory head a=memory route a) -> (forall ws item,Yaz head ws item ->forall b len,piece b len ->forall c k,YV item c k ->YU b len c k) ->YzS head dir(w2n tx) /\YLF head dir.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet T Keep Away.
assert(AtHead:YrD head dir(w2n tx)parts records zones index).
{ refine(Yivh route head q bs tx log msg fence first packet stop(Yaj piece packet stop)dir parts records zones index M Path H Room Frozen Span(fun b len R=>or_introl R) (or_intror(conj eq_refl eq_refl)) (Yey head bs tx msg fence first _ owns T _)_).
- intros b len[I|[-> ->]];[exact(Sub b len I)|exact Packet].
- intros a(_&Hi&b&len& [I|[-> ->]] &W).
+exact(Keep b len I a W).
+unfold YC in W;lia. }
split;[exact(YhZt _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(top&New&_&Key&Ready).
exists top,parts,records,zones,index;split;[exact New|split;[exact Key|split;[exact Ready|]]].
destruct Frozen as(hp&Old&_).
intros ws item Live b len P;apply(Away ws item Live b len).
exists hp;split;[exact(proj1 Old)|].
destruct P as[D|I];[left|now right].
refine(YwP route head hp top dir parts parts records zones Old _ b len D).
intros c k C a W;refine(Keep c k _ a W);exists hp;exact(conj(proj1 Old)(or_introl C)).
Qed.
End Qcly.
Module Qclz.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaE Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfY QJ5 QJ QaH QY Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QcO QQ QGy QwE Qqs Qfh Qnq QRs QaG Qa3.
Import QclV Qfv Qb6H Qb6L QO1 Qcb3.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qckw QclW Qclm Qcll Qas Qj5 Q1l Qcls QbKQ QfG Qao Qclt Qcly Qclv Qfh QcD Qbv Qbs Qae QY Qa8 Qat QaE Qau.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps(piece:word 64->N->Prop):=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head -> (~YA2 head ->~YBJ head -> (forall b len,piece b len ->forall a,YC b len a ->memory head a=memory post a) /\ (forall ws0 item,Yaz head ws0 item ->forall b len,piece b len ->forall c k,YV item c k ->YU b len c k)).
Theorem creation_layout_from_steps parts records zones index:mapped route ->reached Qbv.YdR route YaA after ->Yn route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->YrD route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) -> (forall b len,piece b len ->forall a,YC b len a ->memory after a=memory route a) ->creation_directory_steps piece ->creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep&Away).
refine(Yivi route head driver bs tx log msg fence first packet stop wide dir parts records zones index M(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Hit Visit))H Before Room Frozen Span Sub Packet(proj1(proj1 Live))_ Away).
destruct Ready as(_&_&_&_&Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo&Hi);unfold YC in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.
End Qclz.
Module Qcm0.
  Import Qb3M Qck2 Qck4 QL9 QRs Q37 Qcgu QbC QaQ.
Import HostMemory.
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
Import QfJ Qb2 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qd6 QJ Qab QyO QcB Qat QaT Qae Qa0 Qco.
Import alignment.
Import QcjR Qab.
Import lemmas.
Import QEP QWk QL9 QRs Qng QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qag QU QcF Qaa Qao QQ QaH QfG QyC Qac QJ Qaj Qj5 Qfv QaQ QN QG Qae Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Import QcdQ Qat Qa0.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import Qcat QQ Qaf QU QaP QcjV Qa8 QRs Q37 QWk Q3B QcjW Qck4 Qck5 Qcjh QckK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q1l Qbg QbX QQ0 Qa7 QhU Qah QaW.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Class ReadPieces:Type:={read_piece:word 64->N->Prop;YR5:word 64->word_lab 64->Prop;read_world:word 64;read_block:word 64}.
Section Reads.
Context {reads:ReadPieces}.
Definition read_names(s:S):=FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord read_block).
Definition read_band(log b:word 64)len:=w2n log+YP<=w2n b \/(w2n read_world<=w2n b/\w2n b+len<=w2n read_block).
Definition reads_kept(log:word 64)(owns:word 64->N->Prop)(tx:word 64)(s:S):= (forall b len,read_piece b len ->owns b len/\read_band log b len/\w2n b+len<=w2n tx) /\ (forall b len a,read_piece b len ->YC b len a ->YR5 a(memory s a)) /\read_names s.
Definition untouched_reads(log:word 64)(owns:word 64->N->Prop)(s:S)tx fence:=Yp6 s tx fence/\reads_kept log owns tx s.
Lemma read_names_kept(s t:S):FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->read_names s ->read_names t.
Proof. intros W B(Ws&Bs);split;[now rewrite W|now rewrite B]. Qed.
Lemma reads_keep(s t:S)log owns tx:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall b len a,read_piece b len ->YC b len a ->owns b len ->read_band log a 8 ->w2n a+8<=w2n tx ->memory t a=memory s a) ->reads_kept log owns tx s ->reads_kept log owns tx t.
Proof.
intros W Bk K(B&V&N0);split;[exact B|split;[|exact(read_names_kept s t W Bk N0)]].
intros b len a P C;destruct(B b len P)as(O&Lo&Hi).
rewrite(K b len a P C O);[exact(V b len a P C)| |].
- unfold YC in C;destruct Lo as[Lo|(Lo&Up)];[left|right];lia.
- unfold YC in C;lia.
Qed.
Lemma block_run(p:prog 64)(s t:S)r:code s=Yi ->keeps_key(strlit "bs")YeX4 p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C K Run.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "bs")ltac:(cbn;tauto))as Keys;apply andb_true_iff in Keys as[Closed _].
exact(Yap _ _ Closed(p,s)C K r t Run).
Qed.
  Lemma world_run(p:prog 64)(s t:S)r:code s=Yi ->keeps_key(strlit "ws")Ydx p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K Run;exact(Yap _ _(proj1 ws_pointer_after_init)(p,s)C K r t Run). Qed.
Lemma world_reach(p q:prog 64)(s t:S):code s=Yi ->keeps_key(strlit "ws")Ydx p=true ->reached p s q t ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K At;exact(proj2(Yai _ _(proj1 ws_pointer_after_init)p s q t C K At)). Qed.
Lemma same_journal {guard:word 64->N->Prop} bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeG tx log s ->(untouched_reads log guard)s tx fence ->YeG tx log t/\(untouched_reads log guard)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Reads).
destruct(Qcjh.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(conj F(conj U(reads_keep _ _ _ _ _ ltac:(now rewrite Gl)ltac:(now rewrite Gl)_ Reads)));intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->YeG tx log e ->(untouched_reads log guard)e tx fence ->YeG tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L W Wk Fee(St&Reads).
destruct(QWk.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YmJ e h0 hp P0 C);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk F _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply J;destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;lia.
Qed.
Lemma fee_links_scratch {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") -> (forall w a,FLOOKUP(globals e)(strlit "ws")=Some(ValWord w) ->w2n w<=w2n a ->w2n a+8<=w2n bs ->w2n a+8<=w2n hp ->memory site a=memory e a) ->YeG tx log e ->(untouched_reads log guard)e tx fence ->YeG tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Wk LowW Fee(St&Reads).
destruct(Q3B.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
destruct G as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YmJ e h0 hp P0 H);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk K _ Reads)));intros b len a Pc Cw Ow Lo Hi.
destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;[apply O;lia|apply(LowW _ a Wn);lia].
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitc s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeG tx log s ->(untouched_reads log owns)s tx fence ->YeG tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Reads).
destruct(QcjW.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I) (block_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(YihT s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I)b len a Ow Cw).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yca(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->(untouched_reads log owns)s tx fence ->YeG tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Reads).
destruct(Qck4.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M) (block_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(YihT s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M)b len a Ow Cw).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeG tx log s ->(untouched_reads log owns)s tx fence ->YeG tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(Yits s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YXq s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yp6 en tx fence).
{ destruct St as(St&_);refine(YitZ s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:reads_kept log owns tx en).
{ pose proof(proj2(proj2(proj2(proj2 St))))as Bn;rewrite Bs in Bn;injection Bn as Bn.
refine(reads_keep s en _ _ _ _ _ _(proj2 St)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- apply Nm;now left.
- intros b len a _ _ _ Lo Hi;apply Write;destruct Lo as[Lo|(Lo&Up)];rewrite<-?Bn in*;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YCn fin t tx log End Jf))|].
change((untouched_reads log owns) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikD e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->YeG tx log e ->(untouched_reads log guard)e tx fence ->YeG tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L Wk Fee(St&Reads).
destruct(QckK.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YmJ e h0 hp P0 B);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk E _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply I;lia.
Qed.
Lemma reads_wider(s:S)log(owns more:word 64->N->Prop)tx fence: (forall b len,owns b len ->more b len) ->untouched_reads log owns s tx fence ->untouched_reads log more s tx fence.
Proof. intros Sub(St&B&V);refine(conj St(conj _ V));intros b len P;destruct(B b len P)as(O&X);exact(conj(Sub b len O)X). Qed.
Lemma reads_narrow(s t:S)log(owns more:word 64->N->Prop)tx fence last:untouched_reads log owns s tx last ->untouched_reads log more t tx fence ->untouched_reads log owns t tx fence.
Proof. intros(_&B&_) (St&_&V);exact(conj St(conj B V)). Qed.
Lemma reads_return(s t:S)log(owns more:word 64->N->Prop)tx fence(A:Prop):untouched_reads log owns s tx fence ->A/\untouched_reads log more t tx fence ->A/\untouched_reads log owns t tx fence.
Proof. intros Old(L&New);exact(conj L(reads_narrow s t log owns more tx fence fence Old New)). Qed.
End Reads.
  Lemma world_order input ctxt s0 k p(x:S)w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yfu Yea ProofBatch0087.QsE.Y3S ProofBatch0087.QsE.Yfi0 p=false ->reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->Ya6 start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Cut At)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Y75 input ctxt s0 k st D Init)as(h&v&b&it&_&_&_&_&_&Work& (Name&_) &_).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ _ _ _(YJ _ _(proj1 M)_ _ Init) (proj2 ws_pointer_after_init)Path)),Name in W.
injection W as<-;exact Work.
Qed.
Ltac world_code:=first[assumption|match goal with M:mapped ?s|- code ?s=_=>exact(proj1 M)end|match goal with M:mapped _|- _=>exact(proj1 M)end].
Ltac YHa:=first[reflexivity|match goal with G:globals ?t=_|- FLOOKUP(globals ?t)_=_=>rewrite G,?FLOOKUP_UPDATE;reflexivity end|match goal with R:evaluate(?p,?s)=(_,?t) |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>exact(world_run p s t _ ltac:(world_code)ltac:(vm_compute;reflexivity)R)end|match goal with R:reached ?p ?s ?q ?t|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>exact(world_reach p q s t ltac:(world_code)ltac:(vm_compute;reflexivity)R)end|match goal with G:Yj ?t=Yj ?s|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>change(FLOOKUP(globals(Yj t))(strlit "ws")=FLOOKUP(globals(Yj s))(strlit "ws"));now rewrite G end].
End Qcm0.
Module Qcm1.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhx Qdp Qbl QT QU Qb4C QcF QQ Qac Qd6 QdK QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3o QcX Qb2 QT Qag Qan Qah QQ Qai Qaf QJ Qcv QaQ QN QG Qb3n Qhp QhG.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaC Qb2 Qas QZ QT QIq QHR QU Q0i QbU QaE QQ Qac Qd6 QJ QcB Qae Qa0.
Import alignment.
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
Import QaC Qas QZ QT QU Q0i Q1F QbU QaE QQ Qac Qd6 QJ Qab Qaj QcZo Q5S QcB Qkq QNX Qae Qbs QE7 Qww.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QaQ Qb2 QQ QN QT Qao QcB Qaj QbMg Qab QaV QcF QJ Qaf QY QfP QdK Qak Qac Qae Qad QU.
Import panProps.
Import Qcap QwE Qcf.
Import HostMemory.
Import QbMW Q2Q QcHH Qdv QbLe Qj5 Qai Qd6 QvW Qas QG.
Import QL9 QWk Q3B QcjW Qcat Qck5 Qcjh QwB QxJ QhV QcB QZI QcZo QcZp Qb3o Q7L Q1l Qcm0 Qyq QclL QclM QQR QclN Qd2 Qd3 Qay QcGr QbX.
  Section Reads.
Context {reads:ReadPieces}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg:word 64)(owns:word 64->N->Prop)(tx log fence:word 64)(s:T):=YeG tx log s/\(untouched_reads log owns)s tx fence.
Definition with_count rn(s:T):T:=set_globals((globals s|+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) ->with_count rn s=s.
Proof.
intros H V;unfold with_count.
assert(E:(globals s|+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key))as[<-|N1];[now rewrite V|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->key<>strlit "ws" ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intros N N1;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yt7 s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count Wk(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Wk Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg owns tx log fence(with_count rn s) ->fee_rows msg owns tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _ _);unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qd2.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid -> (forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya6 start w) ->fee_rows msg owns tx log fence en ->fee_rows msg owns tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time WorkEn Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(KeyOwn:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
pose proof(proj1(proj2(proj2(proj2(proj2 Rows)))))as WorldEn.
assert(Worlds:forall q x,reached getter en q x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord read_world)).
{ intros q x At;rewrite(world_reach getter q en x(proj1 Me)ltac:(vm_compute;reflexivity)At);exact WorldEn. }
assert(WorldMid:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run getter en mid _(proj1 Me)ltac:(vm_compute;reflexivity)Run);exact WorldEn. }
rewrite<-(with_count_same rn mid End WorldMid).
refine(proj1(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg owns tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbD getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside)(Worlds _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk(eq_trans(world_run setter call z _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)(Worlds _ _ Inside))).
destruct(YepL getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEX YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At)(Worlds _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At)) (eq_trans(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)(Worlds _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkG x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YEO x z a v(proj1 Mx));[|exact Ev].
apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yh2 child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yrx child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YD bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)ltac:(intros wx a Nwx Lox _ Top;destruct(WorkEn wx(eq_trans(eq_sym(world_reach getter child en x(proj1 Me)ltac:(vm_compute;reflexivity)At))Nwx))as(Fr0&_&_&nb&Nb&Nr);destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x wx D Origin At ltac:(intros z0 Nz;pose proof(eq_trans(eq_sym Nb)Nz)as Eqn;injection Eqn as<-;exact Nr))as(nib0&Bound0&Gap0);rewrite Bound in Bound0;injection Bound0 as<-;destruct Kind as[->| ->]; [apply(YkG x z a v(proj1 Mx));[|exact Ev];apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia|apply(YEO x z a v(proj1 Mx));[|exact Ev];apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia])Fee St).
- rewrite(with_count_same rn en Count WorldEn);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbF en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(YnC en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbF u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzs en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(YyN en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Ywz tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Ywz,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y15 en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeZ(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall u,reached move en commit u ->YbF u log) ->YbX bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya6 start w) ->fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut WorkEn Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J W0.
split;[exact(YQq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J W0 Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YO7 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YLr en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia) (fun w Nw=>WorkEn w(eq_trans(eq_sym(world_reach move getter en u(proj1 M)ltac:(vm_compute;reflexivity)At))Nw))Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(YivJ en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J W)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Reads.
End Qcm1.
Module Qcm2.
  Import QVH QWR Qhx.
Import QaC Qas Qay.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QvW QGy QwE Qcar Qdv Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa2 QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QKn QUE Qd7 QJ QaV Qab Qaj QO1 QcB QOn Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QdC QX6 Qao.
Import alignment.
Import Qcb3 QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB QhV Qbn8 Qxj QclO Qcli Q1l Qcm0 Qcm1.
Import Qaf QjX QfZ QVs QdK Qcll QclW Qckw QOn Qyq.
Section Reads.
Context {reads:ReadPieces}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygxb input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrt ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhR,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YD bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(YkX _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl)) (All(strlit "ws")ltac:(cbn;tauto))ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YrY)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qd3 Qan.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Qj5.wrapper_packet_origin start cut prepared post msg packet -> (forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->YbF q log) ->reached QG.entry_call start prepared post ->reached prepared post Yce x ->cut<=clock x ->Yj en=Yj x ->reached prepared post(Yh guestFn_frame_start)en ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->cut<=clock mid ->Yj head=Yj mid ->YfnF en child ->Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->Live head/\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(Ykt en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeDj en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YrY)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(YivV Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl)) (Keys(strlit "ws")ltac:(cbn;tauto))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qj5.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcar.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yihb input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YihI Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:Qyq.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count World0))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log) (set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.
End Reads.
End Qcm2.
Module Qcm3.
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
Import QcD QZ Qab Qcy Q4g QN Qau Qa8 QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qhc Qaa QnI.
Lemma Yivj(s:S)w bs item:Yaz s w item ->Ych s w bs ->w2n w+40<=w2n(Yq item) /\w2n(Yq item)+88<=w2n bs.
Proof.
intros(h&_&_&_&_&_& (_&Slot) &_&Low&_) (lo&hi&_&tab&bound&kinds&live&child&Cell&End&_).
unfold Yl in Slot;rewrite Slot in Cell;injection Cell as<-;auto.
Qed.
Lemma Yivk(s t:S)w bs item:Yaz s w item ->Ych s w bs ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) -> (forall a,w2n w<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->forall v q,Yaz t v q ->v=w/\q=item.
Proof.
intros L P Key Keep v q T.
destruct(Yivj s w bs item L P)as(Low&High).
destruct L as(h&_&_&_&_&_& (_&Slot) &_&_&R).
destruct T as(k&_&_&_&_&K& (_&Q) &_&_&Ready).
rewrite Key in K;injection K as<-;split;[reflexivity|].
assert(E:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl t b i=Yl s b i).
{ intros b i A B;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
rewrite E,Slot in Q by lia;injection Q as Addr.
rewrite<-(Yrq t k q(YaQ t k q Ready)), <-(Yrq s h item(YaQ s h item R)).
unfold YC6,YP0.
rewrite<-Addr;now rewrite !E by lia.
Qed.
End Qcm3.
Module Qcm4.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcTj QfY QJ5 QJ QaH Qd6 QaQ Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QcO QGy QwE Qqs Qnq QRs Qa3.
Import QclV Qfv QO1 Qcb3.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qckw QclW Qclm Qcll Qas Qj5 Q1l Qcls QbKQ QfG Qb1J Qao Qclt Qcly QcD Qbs Qa8 Qat Qau Qclz Qcm0 Qcm2.
Import Qcm3 QnI Qhc Qab QRa.
Lemma Yivl(s:S)bs tx msg fence first(wide:word 64->N->Prop)world item:Y7 s bs tx msg fence first wide ->wide(n2w 88)(w2n bs+80-88) ->Yaz s world item ->Ych s world bs ->Y7 s bs tx msg fence first(fun b len=>wide b len \/ (b=world/\len=w2n bs-w2n world)).
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&F&M& (Rows&Pairs) &ND&Size)Prefix L P.
destruct(Yivj s world bs item L P)as(Low&High).
destruct L as(_&_&_&_&W&_).
assert(Min:88<=w2n world)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
exists h,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj O(conj F(conj M(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Rows r I)as(R&Q);split;[exact R|].
intros b len c k[X|[-> ->]]Seg;[exact(Q b len c k X Seg)|].
specialize(Q _ _ c k Prefix Seg);unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Q;lia.
- intros b len[X|[-> ->]];[exact(Size b len X)|lia].
Qed.
Lemma Yivm(s:S)msg tx fence frame(wide ext:word 64->N->Prop): (forall b len,wide b len ->ext b len) ->transfer_fields s msg tx fence frame wide ->transfer_fields s msg tx fence frame ext.
Proof.
intros Sub(Rows&Slot&Src&Dst).
assert(G:forall addr,Yca 20 wide addr ->Yca 20 ext addr).
{ intros addr(B&K);split;[exact B|];intros a W;destruct(K a W)as(b&len&O&C);exists b,len;exact(conj(Sub b len O)C). }
split;[exact Rows|split;[exact Slot|]];destruct Src as(x&X&LX);destruct Dst as(y&Y&LY).
split;[exists x;exact(conj X(G x LX))|exists y;exact(conj Y(G y LY))].
Qed.
End Qcm4.
Module Qcm5.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaC Qdv QaE Qau QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcTj QfY QJ5 Qai QJ QaH QG QY Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QclT Qckc QcjO QcO QGy QwE Qqs Qnq QRs Qa3 Qay.
Import QclV Qfv QO1 Qcb3.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qckw QclW Qclm Qcll QbU Qas Qj5 Qan Qd3 Q1l Qcls QbKQ QfG Qb1J Qao Qclt Qcly Qcl7 Qbs QY Qa8 Qat QaE Qau Qclz Qcm0 Qcm2 Qclk Qcm4 Qcm3 QnI.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k(piece:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->wrapper_packet_origin start lower YaA after msg packet -> (forall p q,reached YaA after p q ->YbF q log) ->reached QG.entry_call start YaA after ->lower<=clock last -> (forall b len,piece b len ->wide b len) -> (forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->Yic after b len) ->creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&Same&Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(proj1(proj2 Initial))as(world&item&_&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&W&_).
destruct(Yivj en world bs item Cache Place)as(Low&High).
set(zone:=fun(b:word 64)(len:N)=>b=world/\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces(fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a)world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len[I|[-> ->]].
- destruct(Span b len I)as(Lo&Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&BT&_).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(Yivl en bs tx msg fence first wide world item(proj1(proj1 Initial))Prefix Cache Place)as Large.
pose proof(@creation_started_reads R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room(fun b len I=>or_introl(Cover b len I))Origin(fun q R0=>Names _ q(reached_trans _ _ _ _ _ _ To R0))Rp PX Tx In At Ev T H Geometry(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial)) (Yivm en msg tx fence frame wide ext(fun b len I=>or_introl I)Fields) (conj Fee(conj St K)))as(_&_&_&_&Final&Key&_).
split.
- intros b len I a A;destruct Ready as(_&_&_&_&Kept).
destruct(Span b len I)as(Lo&Hi);unfold YC in A.
assert(Band:Y9P tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a(or_introl I)A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world(w2n bs-w2n world)a(or_intror(conj eq_refl eq_refl)));unfold YC;lia. }
destruct(Yivk en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item(Same world item Cache)).
Qed.
End Replay.
End Qcm5.
Module Qcm6.
Import panLang.
Import QcjO Qya QceP QceM Qcd5 Qb6L Qb6H Qcjg Qby Qcjc Qiz Qf7 QcjR Qcjh QJ Qfv Qcji Qbqi Qcgu QfJ QSq Q37 QRs QL9 Qkf QaK Qcjj Qcd0 QaH Qco QwE QaG Qas Qcjk QvW Qgu Qckb QckV Qd3 Qan Qay QDi QI5 Qcjf QEP Qt8 QSa QQN QT6 QGy Qdv QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ Qfv Qeo QfG QaH Qj5 QaQ Qkx QaC QbU Qas Qae QZ Qac Qaa Qbs Qai QbS Qah QT QN QU QaT Qau QaK Qmm QcB.
Open Scope N_scope.
Import HostMemory.
Import QbKQ QRa Qra Qyc QcjN Qag Qoq Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynv Yco=true.
Proof. vm_compute;reflexivity. Qed.
Theorem process_cache_from_tail(Post:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop),let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yco en msg packet ->reached QG.entry_call start Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yn0 en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet -> (forall after last hp,reached Yco en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key Y58 ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yn0 after bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start after bs arr tx msg fence first packet ->Post last) -> (forall x y,Yj y=Yj x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered Origin Root Run Cut Name MsgEnd Span(Group&Catalog)Seed Live Tail PostFrame.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycm _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yh3v input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(Yhr en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _(proj1 M)_ _ Root)open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)as(Cold&Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(YfnJ en bs tx msg fence first owns Group))MsgEnd Span After Cold Current).
Qed.
Import QX9 QeJ Qb2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb3 Q7m QcWr QcfZ Qcdh Qcdi Qckc Qckd QUp QOF Qcku Qce8 Qckx Qcki QbJ Qaw Qcl0 QcXh QU4 QSj QPT Qmq QJ5 Qfp Qpf Qbv Qxj QaX QFk QfJ Qdv Qcl4 QcF QcU Qcl5 Qco Qkf Qb4H QaH Qcl6 QclX QGy QFe.
Import QcGj QEm QaM QeP Qckw Qclh QclR QclW Qclt Qqs QnO Qclv Qclu Qclw Qclx Qclz QlL Qms Qcm5 Qclk QnI.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yivn(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yco en msg packet ->reached QG.entry_call start Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Yn0 en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->forall after last hp,reached Yco en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key Y58 ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yn0 after bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start after bs arr tx msg fence first packet ->YeG tx log after ->Yp6 after tx fence -> (depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after last frame).
Definition Yivo site ls ret val:=Yiqg start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yn0 site bs pl rows n bo arr tx log buf msg fence first ->YdS start entry bs arr ->YeG tx log entry -> (sourceBase<=w2n ptr ->Yivn entry msg tx log buf dir floor fence first owns) /\ (ptr=n2w 0 ->YdG entry dir(Yc2(Yic entry)tx) /\YbG entry msg/\ ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1))).
End Children.
Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame(ready:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->YbX bs tx log bo arr floor -> (forall p s,reached YaA after p s ->YbF s log) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->process_cache_exit start finish bs arr tx msg fence first packet/\ ((YA2 head \/YBJ head ->Qckt.YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->Qckt.YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ AtAfter(reached_trans _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower YaA after msg packet D AfterOrigin)as(output&InitOut&FromOut).
pose proof(reached_trans _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop, (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcu.finish_body en ->Ykx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower YrE).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YZT input ctxt s0 k lower Qcu.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcu.finish_body en ->Ykx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcu.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcu.finish_body en ->Ykx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YikW start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YikX input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt))) (fun p st Hit=>JournalAt p st(reached_trans _ _ _ _ _ _ DriverAt Hit))M Seeds(reached_trans _ _ _ _ _ _ AtAfter(reached_trans _ _ _ _ _ _ AtPost VisitHead))DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo) (ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo) (Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
refine(Qcle.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
Qed.
Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->YbX bs tx log bo arr floor -> (forall p s,reached YaA after p s ->YbF s log) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame(fun _=>True)D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.
Import Qaa QcB.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(base wide:word 64->N->Prop)frame(x h t:S)hp:YbX bs tx log bo arr floor -> (forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->transfer_fields x msg tx fence frame wide ->Yaw x ->Yqy x bs pl rows n bo arr tx log buf msg fence first ->mapped h ->Yj h=Yj x ->table_heap_frame h t hp hp -> (forall k,List.In k Qcl9.Yium ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->Qckt.YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live(_&_&_&key&Field&Query)Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(Yhr h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap(Names _ ltac:(right;right;right;left;reflexivity)) (Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables&Reg).
split.
- refine(Qcko.YiuN _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _(Qcko.YiuM _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq(conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(Yey t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top&_&_&_&Ptr&_&_&_&_&_&Fit&EndHeap&_).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
unfold Yl;rewrite(table_older_words _ _ _ _ Heap)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal(@memory _ _)Eq:memory h=memory x).
Qed.
Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->Ylv bo arr pl rows n bs(fun c=>c=ws)site ->YHo site ->Yivo start lower bo arr pl rows n bs ws site ls ret val ->wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
assert(FeeStart:YeG tx log s).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&_).
destruct(FeeSite bs tx log Bs Ts(proj1(proj1 Journal))ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc site s eq_refl Ln)(YCn site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process&Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Layout as(_&_&_&_&_&Sk0&Log0&_).
assert(KeyLog:w2n(YD bs)+64<=w2n log).
{ pose proof Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J&Cap&_&After&_).
change(FLOOKUP(globals site)sk_key=Some(ValWord(YD bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as<-;rewrite Log0 in J;injection J as<-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0&LB0&BA0&AX0&_).
destruct(Create Zero)as(Limit&Order&Roots&Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_&_&_&_&_&_&_&_&TxFit&Fence&_).
pose proof Layout as(_&_&_&_&_&_&_&_&EntryCatalog).
assert(RouteLimit:YdG route dir(Yc2(Yic s)tx)).
{ refine(Yivf s route bs pl rows n bo arr tx log buf ws dir floor(w2n fence)packet stop(Yic s) (path_mapped _ _ _ _ M At)EntryCatalog Limit ltac:(lia)Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(Yivg site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(Yic s)Seed Warm(proj2 Journal)Tables SiteFrame Span(fun k I=>Keys k(or_intror(or_intror I)))RouteLimit)as(parts&records&zones&index&Frozen&PieceBounds&Protected&Big&Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->Yic route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world&item&_&Place&L0&_).
refine(YivW s route bs packet stop world item Prefix ltac:(lia)_ L0 Place w q Z).
apply GKeep;unfold Yrt;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in*.
set(base:=Yaj extended packet stop)in*.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached YdR route create_branch route).
{ rewrite(proj2 YrZ);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yepv route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack(FeeCreation&J0&DeployKeep)Ln Bag.
pose proof(reached_trans _ _ _ _ _ _ Outer To)as Path.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))). }
assert(Nm:YbF en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(YmC Ybe s _ en log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL&LB&BA&AX&AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base M(Yac _ _ _ D)U P Root(proj2 Journal) (or_intror(conj eq_refl eq_refl))Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(YbD _ en _ st(strlit "process_message")_ Yco ls0 rt0 Rst ltac:(split;reflexivity)Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower Yco call msg packet).
{ destruct Src as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->base b len).
{ intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall&LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop D U P Src Name J0 Ln BL ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 TablesCall) (or_intror(conj eq_refl eq_refl))Span Before)as(BagCall&CC&PC&PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet/\ Qckt.YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Eq(Q&R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q) (Qclc.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(proj2 Journal)x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P call z fr msg tx log buf dir floor fence first packet stop extended OriginCall(reached_trans _ _ _ _ _ _ Root VisitCall)Eval Tz LocalMsg Room Span TablesCall CC PC _ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)as(wide&Inc&Group&Env&Empty0&Zero0&Placement&Transfer&MsgKeep&ReadKeep).
assert(WrapperKeep:forall a,Qat.YC msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a(or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qat.YC in W;lia. }
assert(BK:w2n bs+80<=w2n(YD bs)).
{ apply YlI;destruct(proj1 Reg)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:nonce_fee tx log fence after).
{ refine(QclO.fee_rows_growth call after bs tx log msg fence first base hp hp(proj1 TablesCall)_ HF ltac:(lia)_ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold Y58;cbn;tauto. }
assert(Protect:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached YaA after p a ->YbF a log).
{ intros p a Hit;refine(YmC QcU.creation_body en p a log(YJ _ _(proj1 M)_ _ Root)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ VisitCall(reached_trans _ _ _ _ _ _ Visit0 Hit))Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->Yic after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world&item&_&Place&L0&_).
pose proof(proj1 TablesCall)as(g&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold Yn in Ptr,P0;rewrite P0 in Ptr;injection Ptr as<-.
refine(YivW call after bs hp hp world item HF ltac:(lia)_ L0 Place w q Z).
exact(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root VisitCall))open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k(frozen_piece route dir parts records zones index)D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0(fun b len W=>Inc b len(or_introl(or_intror W)))PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr route parts records zones index(path_mapped _ _ _ _ M Visit) (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)ltac:(lia)ltac:(lia)Frozen PieceBounds(fun b len W=>Inc b len(or_introl(or_intror W))) (Inc _ _(or_intror(conj eq_refl eq_refl)))_ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo&Hi);unfold Qat.YC in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia)ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia)Names0 Order WrapperKeep Placement Transfer Launch)as(Drive&Inactive).
assert(Bundle:Yqy after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world&kb&X&Old);exists world,kb,X.
pose proof(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root VisitCall))open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YiS3 call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post input ctxt s0 k after last0 fr D eq_refl U P Seeds(proj2 Journal)Orig0(Names0 _)At0 Layout0 Link(path_mapped _ _ _ _ M At0)Named0(proj1(proj2 Layout0))Run0 Cut0(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0(conj(conj Group(proj2 Reg0))(conj Cold1 Current))Transfer Size NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Protect Env Empty0 Zero0 Placement(YuA call after bs tx msg fence first base hp hp(proj1 TablesCall)HF LinksCall)Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr(creation_prepared after msg tx log fence fr wide)D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)Names0 Orig0 At0 Before0 Protect Drive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit&Result).
assert(Early:YA2 head \/YBJ head ->Qckt.YGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)as((Caller&JournalH) &Untouched&SameTarget).
pose proof(Names0 _ head(reached_trans _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
split.
- exact(conj Caller(YitQ head bs pl rows n bo arr tx log buf msg fence first ltac:(lia) (YlI bs ltac:(lia))ltac:(lia)NamesH Untouched JournalH(proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_&_&_&dst&WordAt&Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre& (Rt&Ct) &Key).
exact(conj Exit(conj Pre(conj(conj(Yey finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr x h t top(proj2 Journal)Inc(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output&Out0&Sub).
assert(J:YbF call log).
{ refine(YmC QcU.creation_body en _ call log(YJ _ _(proj1 M)_ _ Root)_ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_ ltac:(lia) (proj2 Journal)J(ex_intro _ output(conj Out0(reached_trans _ _ _ _ _ _ Sub Hit))) (reached_trans _ _ _ _ _ _ Root Hit)Room).
intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet M(Yac _ _ _ D) (YeV input ctxt s0 k _ _ en _ D Root(or_introl eq_refl))U P Root Ex ltac:(lia)Name Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(Path:reached YdR route(Yh guestFn_account_deployable)en)by exact(reached_trans _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len/\Qat.YC b len a).
{ intros a[W|(_&Hi&b&len&R&W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qat.YC in*;lia].
- destruct R as[R|[->_]];[now exists b,len|unfold Qat.YC in W;lia]. }
split.
1:{ pose proof(Yhnk site route ls ptr bs tx msg fence first packet stop extended(YJ _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call)as Operand.
destruct Geometry as(BL&LB&BA&AX&_).
refine(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_(reached_trans _ _ _ _ _ _ Visit Path)Room _ KeyStart KeyLog ltac:(lia) (proj1 Operand)Reg Ex ltac:(lia)_).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
- intros p l[R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world&item&_&_&_&_&G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(YK4 _ _ _ route en eq_refl _).
refine(QclO.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
+left;right;auto.
+apply GKeep;unfold Yrt;cbn;tauto.
+exact(YK4 _ _ _ s site eq_refl(conj FeeStart(YitW s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended(creation_watch msg log packet base)D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros a[[L H]|[L[H _]]];lia) (fun b len R=>or_introl(or_introl(or_introl R)))Saved en mid v packet stop _ _ _ _ Null _ _ _(reached_trans _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span ltac:(intros a[[L H]|[L[H _]]];lia)Reg).
- exact(Yhnk site route ls ptr bs tx msg fence first packet stop extended(YJ _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- exact(Yemv site route ls tx msg bs fence first packet stop extended Storage Cold Tables ltac:(left;left;left;left;left;right;right;right;right;right;auto)Prefix Room).
- unfold YbF;change(YbF route log).
destruct Jnames as(J&Cap);unfold YbF;rewrite !GKeep by(unfold Yrt;cbn;tauto);exact(conj J Cap).
- exact(Yhno site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Null).
- exact(Yhnp site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(Yhnb route en _ _ _ _ _ eq_refl(Yg3d site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))_ _ _ _(reached_trans _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span Reg _ _ Prior).
- exact(Yhnk site route ls ptr bs tx msg fence first packet stop extended(YJ _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- unfold YbF;change(YbF route log).
destruct Jnames as(J&Cap);unfold YbF;rewrite !GKeep by(unfold Yrt;cbn;tauto);exact(conj J Cap).
- exact(Yhnp site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
- exact(Ycc route en eq_refl(Yial s route bs tx msg fence first packet stop extended Tables Prefix(proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
destruct(Yiar s bs pl rows n bo arr tx log buf msg fence first extended Tables(fun b len R=>or_introl(or_introl(or_introl R)))LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage(proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiS3 s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail(fun x=>process_cache_exit start x bs arr tx msg fence first packet)input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior Live after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current)as Sites.
assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(YihX s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cold Storage SendCell Al(or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)PtrLow PtrEnd _ Heap(proj1 Init)HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(Yfne site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more Seed Warm SiteFrame HF(fun name I=>Keys name(or_intror(or_intror I)))Names(proj1 Reg) (or_intror(conj eq_refl eq_refl)))as(Scan0&_).
pose proof Layout as(_&_&Ptr24&_&Geom&SkSite&LogSite&_).
assert(BSKey:w2n bs+80<=w2n(YD bs)).
{ apply YlI;destruct(proj1 Init)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
assert(Recipient:YsN site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(Yenm site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold Yn in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as<-.
pose proof(Yenm en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(Yfnf site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfng site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfng en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h&_&_&_&PtrH&_&Max&_).
unfold Yn in PtrH;rewrite HpStop in PtrH;injection PtrH as<-;exact Max. }
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(YkX _ _ _ _ _ _ _ _ _ _ _))))ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Scan0 Current(proj2 Journal)Before(fun p z R=>JournalAt p z(reached_trans _ _ _ _ _ _ Visit R)) (Yite s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_&LB&BA&AT&_);lia)Joint)as(Loop&ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom) (system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I))) (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl)) (path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields))Dispatch)as Depth.
assert(InitialStorage:Yp6 after tx fence).
{ refine(YitX s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:YeG tx log after).
{ destruct Owned as(world&item&_&_&_&_&G).
pose proof(Yitd site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count(conj(Ycc s site eq_refl(proj1 FeeStart))(YCn s site tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yitd en after bs tx log msg fence first stop stop more(proj1 Init)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y58;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))ltac:(lia)ReplayLoop)as Replay.
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal) (fun p st Hit=>JournalAt p st(reached_trans _ _ _ _ _ _ Visit Hit))AfterOrigin AtAfter Before _ Drive).
intros b len[Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_&LogEnd&BoEnd&ArrEnd&_).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more ltac:(lia)after depth finish handler v(proj1 Reg)FeeAfter InitialStorage Hit Same Md Active Rec Cells Data(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))DepthBody DepthCut DepthFr(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame D eq_refl AtAfter AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right]) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx U P ltac:(lia)FloorBound(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Layout0(proj1(proj2 Layout0))Md Hit Same BSKey KeyLog ltac:(lia) (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Order Depth Replay Nonempty))as((Links&Owner) &StH).
pose proof(YitU handler bs arr tx log Owner)as Clear.
assert(ActiveH:Yam handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd3 handler bs tx msg fence first more _(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(YitV handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveH ltac:(lia)ltac:(lia) (JournalAt _ _(reached_trans _ _ _ _ _ _ Visit To))StH Owner)as(address&LiveH).
destruct Saved as(bank&Bank&_).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet(path_mapped _ _ _ _(path_mapped _ _ _ _ M AtAfter)To) (proj1 Layout0)EvH MsgH Bank Links(proj2 Journal)LiveH Clear Eval(proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds(proj2 Journal)AfterOrigin(fun z R=>JournalAt _ z(reached_trans _ _ _ _ _ _ Visit R))AtAfter Layout0 Link(path_mapped _ _ _ _ M AtAfter)Named(proj1(proj2 Layout0))Exec T(or_intror(conj eq_refl eq_refl))Before(conj Reg(conj Cold0 Current))Fields(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Scan0 _(system_builder_storage_key_bound _ _ _ _ _ _ Geom) (system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Children).
intros b len[I|I];[left;left;now left|now right].
Qed.
End Qcm6.
Module Qcm7.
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
Import QT QaP QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Import HostMemory.
Import Qagf Qcaj QeJ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Clear.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdS start x bs arr).
Local Abbreviation Found:=(YihG start bs arr).
End Clear.
End Qcm7.
Module Qcm8.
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
Import QT QaP QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qage QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcaj Qcm7.
End Qcm8.
Module Qcm9.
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
Import QT QaP Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation Yp9:=(Yh guestFn_get_account).
Import HostMemory.
Import Qagg Qcaj QeJ ProtectedGlobal.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdS start x bs arr).
Local Abbreviation Found:=(YihG start bs arr).
End Lookup.
End Qcm9.
Module QcmA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaP QeX Qbc Qab Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Effects.
Variable writer:funname->bool.
Fixpoint pure_callee(fuel:nat)(f:funname):bool:=writer f||bool_decide(f=strlit "trap_with") ||arithmetic_reader 8 f||match fuel with O=>false|S d=>match FLOOKUP Yi f with|Some(_, (b,_))=>checked_frame_control(fun _=>false)(pure_callee d)b|None=>false end end.
End Effects.
End QcmA.
Module QcmB.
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
Import QT QaP QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qage QeJ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcaj Qcm7.
Import Qcm8 Qcm9.
Section Mutations.
Context(start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdS start x bs arr).
End Mutations.
End QcmB.
