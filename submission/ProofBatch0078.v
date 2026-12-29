From Candidate Require Import ProofBatch0070 ProofBatch0069 ProofBatch0054 ProofBatch0011 ProofBatch0002 ProofBatch0077 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0068 ProofBatch0074 ProofBatch0055 ProofBatch0073 ProofBatch0056 ProofBatch0061 ProofBatch0063 ProofBatch0045 ProofBatch0041 ProofBatch0072 ProofBatch0057 ProofBatch0010 ProofBatch0005 ProofBatch0064 ProofBatch0004 ProofBatch0059 ProofBatch0008 ProofBatch0058 ProofBatch0009 ProofBatch0026 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0071 ProofBatch0019 ProofBatch0075 ProofBatch0076 ProofBatch0062 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qb4V.
Import Base Classical.
Import words.
Import panSem.
Import QmQ Qez Qe9 Qd7 Qdf Qh5 Qar Qad Qac Qkp QWG.

Open Scope N_scope.

Import Qtc Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U.

 

Definition YnG {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcM s hp directory segments records zones/\
Ylr s hp bs pl rows n bo arr tx log builder segments records zones/\
Yett s bs pl rows n bo arr tx log builder buf segments records zones/\
Yv1 directory records zones floor/\floor<=w2n hp/\
YRd segments records zones bs tx buf cell/\
Yeu4 s hp directory segments records zones ceiling.

Lemma YeuA {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YeuB {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->w2n hp<=ceiling ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(Yeu5 s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma YeuC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
Yl t=Yl s ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(Yt1 s t hp directory segments records zones Same Dir).
- split.
+change(Ylr(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(Yety s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Yeu4(Yl t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qb4V.

Module Qb4W.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qar Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm Qatq Qje QdV Qkp Qdf Qhv QqK QyQ QAy QeG Qah QA2 QnQ QkI QYV Qe9 Qau4 Qez QauC Qh5 QmQ Qtc Qem Qd7 Qcj Qaz.

Import QCQ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V.

 

Theorem YeuD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeDW s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(YpQ s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)
as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(Yeu1 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)
as(Index' & (h&dest&index&OldHp&NewHp&Name&Same&Old&New) & (h2&dest2&sindex&OldHp2&NewHp2&SName&SSame&SOld&SNew)).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
unfold Yo in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as<-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeBi hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeFT hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yeu6 s t hp top directory parts more records zones ceiling index sindex
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New SName SSame SOld SNew).
Qed.
Theorem YeuE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YT0 t bs pl rows n bo arr tx log buf cell directory floor/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(YeuB s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(YeuD s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(YeuA t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem YeuF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YT0 t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->YdP s h owns(os++fs) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\Yx q<>tab/\YZ q b len) /\YB b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(YeuE s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End Qb4W.

Module Qb4X.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qgm QcF Qwm QiM Qaz7 Qb1 Qbb QaW.
Open Scope N_scope.
 
Lemma YeuG {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:
YaZ s bs pl rows n bo arr tx log builder ->
List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->Yj s tx w=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&_&Tx&Unique&_)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_&G1) &_);destruct R2 as((_&G2) &_);destruct R3 as((_&G3) &_);destruct R4 as((_&G4) &_);
destruct R5 as((_&G5) &_);destruct R6 as((_&G6) &_);destruct R7 as((_&G7) &_);destruct R8 as((_&G8) &_).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_=>apply List.NoDup_cons_iff in H as[? H]end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
match goal with Ha:Yj s tx ?w=Word a,Hb:Yj s tx ?j=Word a|- _=>
repeat match goal with G:Yj s tx w=Word(Yx ?y) |- _=>rewrite G in Ha;injection Ha as Ha;clear G end;
repeat match goal with G:Yj s tx j=Word(Yx ?y) |- _=>rewrite G in Hb;injection Hb as Hb;clear G end end;
subst a;cbn[List.In]in*;intuition congruence.
Qed.
End Qb4X.

Module Qb4Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM QaW Qbd QaQ Qbs Qar Qaz Qbb Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbt Qcl QaH QU Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEZ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Import Qaz7 Qb4X Qaq Qb1 Qbb.
 
Definition journal_header {F}(s:state 64 F)(tx a:word 64):=
exists j tab,List.In j[16;32;48;64;24;56] /\Yj s tx j=Word tab/\YB tab 88 a.
Definition YeuH {F}(bs tx:word 64)(x y:state 64 F):=
forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/YB tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma YeuI {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny&Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows/\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|
exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)];
(split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma YeuJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:
YaZ s bs pl rows n bo arr tx log builder ->
List.In j[16;32;48;64;24;56] ->Yj s bs 72=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ij Ga Gb Eq;subst b.
destruct(Ybl s bs _ old YaF Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybl s tx tx_rows fresh r Tx Ir)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yj s bs 72=Word(Yx q))in Gq.
change(Yj s tx(record_offset r)=Word(Yx q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YeuI _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem YeuK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y6J block,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YT0 t bs pl rows n bo arr tx log buf cell directory floor/\
(forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaF else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaF]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yx r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybl s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybl s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YDW kind)=Some(ValWord(Yx r))).
{ destruct block;cbn[kind base row]in*.
- exact(YBR s "bs" bs 72(Yx r)Bs Slot).
- exact(YBR s "ts" tx 8(Yx r)Ts Slot). }
change(evaluate(YDV kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YDW kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(Yeu9 s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yx r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a In;rewrite Width in In.
refine(Yxr bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yx r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yebl en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Peer&Keep).
split;[exact Tables|split].
- apply(Yeu9 last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YeuF en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j&tab&Ij&Gj&Cj).
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+exact(YeuJ s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+exact(YeuG s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity)Ij De Gj eq_refl).
Qed.
Theorem YeuL {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y6J block,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YT0 t bs pl rows n bo arr tx log buf cell directory floor/\
YeuH bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YeuK s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep&Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low&Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;unfold Ybq;right;right;right;right;right;split;reflexivity.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qb4Y.

Module Qb4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM QaW Qbd QaQ Qbs Qar Qaz Qbb Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbt Qcl QaH QU Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEZ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Import Qb4Y Qa5 Qas Qad Qio.
 
Lemma YeuM {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:
YaZ s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yj s tx j=Word tab ->
exists hp,Yo s hp/\88<=w2n tab/\w2n tab+88<=w2n hp/\
forall b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YU b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp&old&fresh&H&_&_&_&_&_&_&_&Tx&_&Gr&_).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybl s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;split;reflexivity).
destruct(Yha s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End Qb4Z.

Module Qb4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM QaW Qbd QaQ Qbs Qar Qaz Qbb Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbt Qcl QaH QU Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEZ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Import Qb4Y Qb4Z Qa5 Qas Qad Qio QcW QaA Qap QZ QJH Qae Qbb QaW.
Import Parameters.
 
Lemma YeuN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a:
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->journal_header s tx a ->
w2n a+8<=scratchStart/\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp&old&fresh&warm&H&_&Lim&_&TF&FM&MF&FH&_&Ts&_&Tx&_&Group&_&Bounds)(j&tb&Ij&Gj&Ca).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybl s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;split;reflexivity).
destruct(Yha s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold YU in Sep.
pose proof YeVO;rewrite<-Tq in*;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite Yq in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YeuO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child:
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->journal_header s tx a ->YH child ->
forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo&Hi&_)off Off Eq.
destruct(YeuN s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc&_).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb4a.

Module Qb4b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez Qb1 Qar Qsd Qje QdV QauA Qhv QgK Qbt Qcl Qbs QbA Qas Qaq Qa5 Qd7 Qdf QbR Qh5 QQ QG QN QT QJ Qaf Qab Qaa Qad Qae Qek QU QmQ Qtc.
Open Scope N_scope.

Import Qs7 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Theorem YeuP {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaZ t bs pl rows n bo arr tx log builder/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:Ydi(Ybq bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yeo s hp directory parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Ync s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))
by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(Yd4p s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Ypj s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeDh s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y2J _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(Yeu0 s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
destruct(proj1(proj2 Ix)hp os fs OldHp Block Tx Full)as(sindex&SGlobal&_&_&SReady&_).
refine(Yeu6 s t hp top directory parts parts records zones ceiling index sindex
Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes sindex)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
Qed.
Theorem YeuQ {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaZ t bs pl rows n bo arr tx log builder/\
YT0 t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(YeuB s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(YeuP s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(YeuA t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import QzF Qbo QfQ Qcv Qao Qdy Qqd Qaup QDG Qac Qan Qah Qbp.
Example empty_storage_global:
forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family Ygf)[Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeuR {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygf s ->
YaZ s bs pl rows n bo arr tx log builder ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
w2n YG<=w2n bs ->evaluate(Ygf,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YT0 t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)
as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
assert(NamesS:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]++[Yag true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK&Key).
exact(Yap _ _ OK(Ygf,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(YeuQ s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)NamesS).
Qed.
End Qb4b.

Module Qb4c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU QiL Qcw QaV Qac Qbo QgB Qa1 Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QBS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(YaZ(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yeu9 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.




End ActiveAccountLookup.
End Qb4c.

Module Qb4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBS Qs7 Qqd Qfd QDG Qau QbL QEZ Qez Qsr Qsd Qbp Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QGH Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).


End ActiveAccountLookup.
End Qb4d.

Module Qb4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QnS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).




End ExternalCode.
End Qb4e.

Module Qb4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarS QMJ Qbt QbQ QaW Qbb Qas QbA Qa5 QZ Qaq Qyw QaQ.
Open Scope N_scope.
Import Parameters.
Import Qar Qes QeR QaI QbR Qbs QkX Qfi QlS Qdz QarZ.
Theorem YeuS {F}(s:state 64 F)lo buf hp:
sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf YvL ->
exists account storage(cut:word 64),
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx account)) /\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx storage)) /\
Yau account=28/\Yau storage=60/\YaB s hp account/\YaB s hp storage/\
(forall b n,YZ account b n ->w2n lo<=w2n b/\w2n b+n<=w2n cut) /\
(forall b n,YZ storage b n ->w2n cut<=w2n b/\w2n b+n<=w2n buf).
Proof.
intros Low Fit(acct&_&A&_&stor&NameA&B&Ea&stop&NameS&C&Es&End).
change(w2n stop<=w2n buf)in End.
destruct(YcnA s acct stor(Build_record_table 0 28 32 32)ltac:(lia)
ltac:(split;[change(Yky 28);unfold Yky;tauto|split;[vm_compute;discriminate|reflexivity]])Ea)
as(ra&AddrA&SizeA&_&ReadyA).
destruct(YcnA s stor stop(Build_record_table 0 60 64 32)ltac:(lia)
ltac:(split;[change(Yky 60);unfold Yky;tauto|split;[vm_compute;discriminate|reflexivity]])Es)
as(rs&AddrS&SizeS&_&ReadyS).
assert(Lift:forall r h,YaB s h r ->w2n h<=w2n hp ->YaB s hp r).
{ intros r h(Base&Width&Wide&Content)Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfF s s h hp _ _ _(table_lanes r)_ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(Yda s stor ra b n ReadyA Seg)as(L&H);rewrite AddrA in L;lia.
- destruct(Yda s stop rs b n ReadyS Seg)as(L&H);rewrite AddrS in L;lia.
Qed.
End Qb4f.

Module Qb4g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QkX QW1 QlC QcU Qasp Qasr Qbj QlS Qbh Qbi Qaq Qah Qass Qau6 Qau7 Qau8 Qes QiY QMm Qih Qau9 QGN Qaty Qje QdV Qdf QnQ QA2 Qhv QqK QauA Qe9 QkI QYV QS1 Qh5 Qb4J Qkj Qb4O Qaxj Qb9 Qcj QbR.


Import Qb4P Qbs QeR Qb4f Qar Qic.

 
Theorem YeuT {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf YvL ->
YdP s hp(Ybq bs pl rows n log bo arr(BuilderArena builder)hp)members ->
exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\
Yau r=60/\w2n builder<=w2n(Yx r) /\YaB s hp r/\Yav(YL8 bs hp members)r/\
Yav(fun b len=>b=buf/\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(YeuS s builder buf hp ltac:(unfold sourceBase in*;lia)Fit Tables)
as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_&_&_&C).
destruct(Yha s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(Yx st)88)as(_&_&_).
- left;split;reflexivity.
- destruct(Ss(Yx st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,YZ st b len ->w2n builder<=w2n b/\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(Yx ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:Ybq bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold Ybq;cbn[YpU Ypi];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(Yx st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L&H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer&In&PeerSeg)]].
+left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+right;lia.
+destruct(proj1 Group peer In)as(_&Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YU in*;lia.
- intros b len c k(-> & ->)Seg;right;specialize(Floor c k Seg);lia.
Qed.

 
Definition YeuU {F}(s:state 64 F)bs(arr:word 64):=
exists hp buf r,Yo s hp/\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\Yau r=60/\w2n arr+128<=w2n(Yx r) /\
YaB s hp r/\Yav(fun b len=>b=buf/\len=64)r/\
forall items,List.Forall2(YaR s bs)(block_rows++[YaF])items ->(forall q,List.In q items ->YaB s hp q) ->
Yav(YL8 bs hp items)r.

Theorem YeuV {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->
YFt s bs pl rows n bo arr ->YeuU s bs arr/\builder_indices_apart s.
Proof.
intros Low Before(hp&log&builder&buf&items&H&J&Buf&Tables&Start&Fit&Bl&Gr&ND&Bounds).
destruct(YeuT s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)
as(r&Index&Width&Order&Ready&Apart&Scratch).
split;[|exact(Yets s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite<-(YuE s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.

 



 
End Qb4g.

Module Qb4h.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qar Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk Qb1 Qes QeR Qaq Qdv Qic Qcj Qass QkX Qnl Qbh QbR QGN Qb4g Qb4P.

Example fresh_keeps_storage_global:
forallb(Qah.entry_ok(Yag true)YeA3)(functions guestAst)=true/\
keeps_key(Yag true)YeA3 Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End Qb4h.

Module Qb4i.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qar Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk Qb1 Qes QeR Qaq Qdv Qic Qcj Qass QkX Qnl Qbh QbR QGN Qdf Qe9 Qh5 QkI QauA Qem Qd7 Qhv QqK QnQ QA2 Qatn Q4z QbA Qa5 Qb4J QLG Qmt Qb4g Qb4h Qb4P Qb4O Qb4f Qez.

 
Definition YeuW {F}(s:state 64 F)hp segments records zones:=
forall r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) ->
YaB s hp r ->Yt2 segments records zones r.

 
Definition YeuX {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
(YcM s hp directory segments records zones/\
Ylr s hp bs pl rows n bo arr tx log builder segments records zones/\
YqD s bs pl rows n bo arr tx log builder buf segments records zones/\
Yv1 directory records zones floor/\floor<=w2n hp/\
YRd segments records zones bs tx buf cell) /\
Yetc s bs pl rows n bo arr tx log builder buf segments records zones.



Theorem YeuY {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr ->
YFt s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=Y41 directory last hp in
YeuW s hp parts(fun _=>False)(fun _ _ _ _=>False) /\
YcM s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Yv1 directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y2r s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\
forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->
Ycw parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp&log&directory&buf&items&H&Journal&Buf&Built&Place&Fit&Rows&Group&Unique&Bounds).
destruct(YeAF s directory buf hp Built ltac:(lia))as(last&Name&Index&Gap&After&Empty).
set(parts:=Y41 directory last hp).
assert(Located:88<=w2n directory/\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->Ycw parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(YeuS s directory buf hp ltac:(unfold sourceBase in*;lia)Fit Built)
as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(LastAc:last=Yx ac).
{ destruct Yetq as(Nf&_);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(Yx ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(Yx st))by(destruct(Ss(Yx st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:Yx r=Yx st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(YtL s hp r Ready b len Segment)as Earlier.
pose proof(Yha _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite E0 in Earlier;unfold parts,Y41;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+intros b len(L&S&E&_);auto.
+split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+split.
*intros old B R;destruct(YuE s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready&Apart).
pose proof(Yha _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
assert(S:Ybq bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold Ybq;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y41,YU in*;destruct A;repeat split;try lia.
*intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yx r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yx r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(YtL s hp r Ready b len Segment)as Earlier.
pose proof(Yha _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+split.
*apply Protected;unfold parts,Y41,sourceBase in*;repeat split;lia.
*split.
-- apply Protected;unfold parts,Y41;repeat split;lia.
-- split.
++apply Protected;unfold parts,Y41;unfold sourceBase in Low;repeat split;lia.
++intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YG)with 2701132496 in Floor.
unfold parts,Y41,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.

 
Theorem YeuZ {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YHd s bs pl rows n bo arr ->
YcM s hp0 directory parts records zones ->
Y2r s hp0 bs parts records zones ->
YeuU s bs arr ->YeuW s hp0 parts records zones ->
Yv1 directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
Ycw parts records zones bs 80 ->
Ycw parts records zones cell 8 ->
Ycw parts records zones keybuf 64 ->
Ycw parts records zones(YE bs)52 ->
exists tx log,Yo s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
YeuX t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)
Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(YtI start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcnB t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YczQ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(YczK s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.

destruct(YeBf start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yo in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=Ypf parts hp stop).
assert(Progress:Yo4 hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->Ycw more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:YaZ t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(YczG s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs&bufs&st&Hs&Bufs&SIndex&SWidth&SOrder&SReady&SScratch&SApartAll).
unfold Yo in Hs;rewrite H in Hs;injection Hs as<-.
rewrite Buf in Bufs;injection Bufs as<-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(YuE t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(YuE t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists st;split.
+rewrite(Yap _ _(proj1 fresh_keeps_storage_global) (_,s)(YP _ _(proj1 M)_ _ At)(proj2 fresh_keeps_storage_global)_ _ Run);exact SIndex.
+split;[exact SWidth|split;[exact SOrder|split]].
*destruct SReady as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp stop _ _ _(table_lanes st)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yha s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YB in Cell;apply Cells;lia.
*split.
2:{ exact(conj SScratch(YeDg s hp st parts records zones more records zones SReady(SView st SIndex SReady)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(SApart b len c k(or_introl Pfx)Seg).
-- exact(SApart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Y9Z t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Yda t hq q b len Rq Sq);pose proof(Yda s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeDg s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(Y9Z t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(YtL t hq q Rq b len Seg)as Low.
pose proof(Yda t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YW6 hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YW6 hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YW6 hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YW6 hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(YuE t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(YuE t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yap _ _(proj1 fresh_keeps_index_global) (_,s)(YP _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yha s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YB in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeDg s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Y9Z t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Yda t hq q b len Rq Sq);pose proof(Yda s hp r c k Ready Seg);right;lia.
Qed.
End Qb4i.

Module Qb4j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaq Qaz Qcc QLG Qez Qc1 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbL Qad QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qcc Qdf Qem Qcr Qic Qd7 Qmt Qas QGN QjY Qb4h Qb4P QbA Qn1 Qb4J Qb4Q Qb4U Qb4i Qb4g.

 
Definition Y7T {F}(s:state 64 F)bo arr pl rows n bs cell:=
YeCN s pl rows n bs/\(exists idx,YFj s bo arr idx) /\YHd s bs pl rows n bo arr/\
exists hp directory parts records zones keybuf floor,
YcM s hp directory parts records zones/\
Y2r s hp bs parts records zones/\
Yv1 directory records zones floor/\w2n arr+128<=floor<=w2n hp/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(YE bs)+64<=w2n arr+128/\
Ycw parts records zones bs 80/\
Ycw parts records zones cell 8/\
Ycw parts records zones keybuf 64/\
Ycw parts records zones(YE bs)52/\
YeuU s bs arr/\YeuW s hp parts records zones/\builder_indices_apart s.

Lemma Yeua {F}(s:state 64 F)bo arr pl rows n bs cell:
Y7T s bo arr pl rows n bs cell ->YbP s bo arr pl rows n bs cell.
Proof.
intros(A&B&C&hp&directory&parts&records&zones&keybuf&floor&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&_).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.

Lemma Yeub {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
YeuX s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->
YT0 s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones& (Dir&Snap&Ix&Floor&Bound&Regions) &St)Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.

 
Lemma Yeuc {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YHd s bs pl rows n bo arr ->YeuU s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run(hp&log&buf&old&ai&H&_&_&_&_&_&_&_&_&_&Ga&_&_&Ra&_)
(hs&bufs&si&Hs&_&Gs&_&_&Rs&_)Ap.
unfold Yo in H,Hs;rewrite H in Hs;injection Hs as<-.
destruct(YtI start s t lower M B At U P Cut Run)as(base&Hb&_& (_&Dom&Byte&Older)).
unfold Yo in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
assert(Kept:forall r,YaB s hp r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(Yda s hp r b len R Seg)as(L&E);pose proof R as(Lo&_).
apply Older;unfold YB in Cell;unfold sourceBase in Lo;lia. }
exact(Yetv s t ai si hp hp hp hp Ap Ga Ra Gs Rs
(Yap _ _(proj1 fresh_keeps_index_global)(_,s)Code(proj2 fresh_keeps_index_global)_ _ Run)(Yap _ _(proj1 fresh_keeps_storage_global)(_,s)Code(proj2 fresh_keeps_storage_global)_ _ Run)
(Yetx s t hp ai Ra Dom Byte(Kept ai Ra))(Yetx s t hp si Rs Dom Byte(Kept si Rs))).
Qed.

Theorem Yeud {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start(YQ8 system)s ->
evaluate(YQ8 system,s)=(Some(panSem.Return rv),t) ->
Y7T s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(YQ8 system)s(Yde system)mid/\
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
evaluate(Yde system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid/\
YbP mid bo arr pl rows n bs cell/\
w2n arr+128<=floor/\
w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\
YaZ mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
YT0 mid bs pl rows n bo arr tx log keybuf cell directory floor/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaD Qc1.fresh_tx_call(Yde system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeCS start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(Yeua s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&
Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key&SIx&SView&Apart).
destruct(YeuZ start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views SIx SView Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(Yeub _ _ _ _ _ _ _ _ _ _ _ _ _ Active(Yeuc start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End Qb4j.

Module Qb4k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU QiL Qcw QaV Qac Qbo QgB Qa1 Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QBS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(YaZ(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yeu9 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
 




End ActiveAccountLookup.
End Qb4k.

Module Qb4l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBS Qs7 Qqd Qfd QDG Qau QbL QEZ Qez Qsr Qsd Qbp Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import Qb4k.
Local Opaque evaluate Yi guestAst.

Import QGH Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
 


End ActiveAccountLookup.
End Qb4l.

Module Qb4m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import Qb4l.
Local Opaque evaluate Yi guestAst.


Import QnS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).
 




End ExternalCode.
End Qb4m.

Module Qb4n.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j.

 

Import Qb4m Quw Qaq Qc1 QQl Qf7 Qgg.
 
Theorem Yeue input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out after_block_read u ->
YaZ u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,YB tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
destruct(YEf input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YjQ u fin a0 res(YP _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
End Qb4n.

Module Qb4o.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Import Q8e Qaz7 Qb4X Qb4Y Qeb Qb2 QgG Qaq.
 
Theorem Yeuf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
(forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycy addr(record_key_size row)a ->exists b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yebl en fin bs pl rows n bo arr tx log builder false row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peer&Words).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j&tab&Ij&Gj&Cx);change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab x Ir);[change(Yj(Yl en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(YeuG s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity)Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qb4o.

Module Qb4p.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK Q8e Qb1 Qaz QGN Qatx Qatz Qau1 QAI QqK Qkp Qdf Qhv Qsk QnQ Qfd Qau3 Qau5 Qe9 QauB Qh5 QauD QS1 Qcl Qbs Qu3 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Import Qb4Y Qb4Z Qb4o QgG QZ.
 
Theorem Yeug {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=YE bs in mapped s ->YcM s hp tab segments records zones ->
YaZ s bs pl rows n bo arr tx log builder ->
Yett s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Ylr s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YwH segments buf 52 ->YeBt records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top/\Yo4 hp segments records zones more records zones/\YcM t top tab more records zones/\
Ylr t top bs pl rows n bo arr tx log builder more records zones/\YaZ t bs pl rows n bo arr tx log builder/\
Yett t bs pl rows n bo arr tx log builder keybuf more records zones/\YK0 s t bs pl rows n bo arr tx log builder/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,YB tx 72 a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yo in H;rewrite P in H;injection H as<-.
refine(YeDV s t hp tab segments records zones buf rv
(fun x stop more=>Ylr x stop bs pl rows n bo arr tx log builder more records zones/\
YaZ x bs pl rows n bo arr tx log builder/\
Yett x bs pl rows n bo arr tx log builder keybuf more records zones/\YK0 s x bs pl rows n bo arr tx log builder/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,YB tx 72 a ->memory x a=memory s a) /\
(forall a,journal_header s tx a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&TxKept&HdKept).
assert(Keep:YdH x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(YeC3 x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)
as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y4r x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(Yetz x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y4r s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(Yetz s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeC3 s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU&Retained).
destruct(YeDY u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd7l u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(Yeu7 u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split.
++intros a L E.
destruct(Yd7l u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
assert(Prefix:Ydi(Ybq bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
++split.
**intros a In.
destruct(Yd7l u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
**intros a(j&tb&Ij&Gj&Ca).
destruct(YeuM s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(Yeuf u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&_&Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in*;rewrite W;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
End Qb4p.

Module Qb4q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU QiL Qcw QaV Qac Qbo QgB Qa1 Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.

Import Qb4Y Qb4k.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QBS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(YaZ(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yeu9 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
 
Theorem Yeuh {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,YeuH bs tx x y ->observe x ->observe y) ->
mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last/\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->active_catalog_pair y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeuL x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y6J true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjD _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem Yeui input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,YeuH bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(Yeuh s t addr rv observe Preserve
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7b input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,Yeo en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(YuU en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeF3 input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(Yeu8 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qb4q.

Module Qb4r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBS Qs7 Qqd Qfd QDG Qau QbL QEZ Qez Qsr Qsd Qbp Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import Qb4k Qb4Y Qb4Z Qb4q Qb4l Qad.
Local Opaque evaluate Yi guestAst.

Import QGH Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
 
Theorem Yeuj input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,YeuH bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site,Witness.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(Yeui bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeuR start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low&Early)|[(Lo2&Hi2)|(j&tb&Ij&Gj&Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(YeuM b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' &Hp' &_&Hi' &_).
unfold Qad.Yo in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as<-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qb4r.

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
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import Qb4l Qb4Y Qb4p Qb4r Qb4m.
Local Opaque evaluate Yi guestAst.


Import QnS Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YT0 s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).
 
Theorem Yeuk input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YrO s ->
active_catalog_pair s ->evaluate(YrO,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\
YeuH bs tx s t.
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo0 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(Yeug s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)
as(top&more&Grow&Growth&Final&New&Group' &Index' &_&_&TxK&HdK).
split.
2:{ intros a[(Low&Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(YdbC s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycw parts records zones b n ->Ycw more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YRd in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem Yeul input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,YeuH bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yeuj bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(Yeuk input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qb4s.

Module Qb4t.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j.

 

Import Qb4m Quw Qaq Qc1 QQl Qf7 Qgg Qb4n Qb4s Qb4Y Qb4Z QZ Qad Qbs Qcl QY.
 
Lemma Yeum {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:
YaZ s bs pl rows n bo arr tx log builder ->journal_header s tx a ->
exists hp,Yo s hp/\w2n bs+80<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros G(j&tb&Ij&Gj&Ca).
destruct(YeuM s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp&H&Lo&Hi&Ap).
assert(Pre:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybq;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem Yeun input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out after_block_read u ->
YaZ u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yeum u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp&Hp&Lo&Hi).
pose proof Tables as(hp' &os&fs&Hp' &_&High&_&_&BsG&_).
unfold Yo in Hp,Hp';rewrite Hp in Hp';injection Hp' as<-.
destruct(YEf input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
apply(YjQ u fin a0 res(YP _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
Lemma Yeuo {F}(x s:state 64 F)tx a:
w2n tx+72<dimword 64 ->(forall b,YB tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j&tb&Ij&Gj&Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold Yj in*;rewrite K;[exact Gj|unfold YB;rewrite Yq by lia;lia].
Qed.
Theorem Yeup input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out ext_body s ->
YaZ s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->
YT0 s bs pl rows count bo arr tx log buf cell directory floor ->
w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(YaZ t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\
YT0 t bs pl rows count bo arr tx log buf cell directory floor) /\
forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs&os&fs&Hs&_&HighS&_&TxS&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(Yeul bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd
input ctxt s0 k out s t addr lower rv(fun x=>forall a,YB tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)
Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+exact(eq_trans(Keep a(or_intror(or_intror(Yeuo x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn&_)WTime Witness Seen a[In|Ha].
+rewrite<-(Seen a(or_introl In));exact(Yeue input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+rewrite<-(Seen a(or_intror Ha));exact(Yeun input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(Yeuo en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qb4t.

Module Qb4u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j.

 

Import Qb4m Quw Qc1 QQl Qf7 Qgg Qb4t Qb4Y Qaq Qac.
 
Definition YJI {F}(x y:state 64 F)(tx:word 64):=
forall a,YB tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma YJJ {F}(x y z:state 64 F)tx:
w2n tx+72<dimword 64 ->YJI x y tx ->YJI y z tx ->YJI x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(Yeuo y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma Yeuq {F}(x y:state 64 F)tx:Yl y=Yl x ->YJI x y tx.
Proof. intros E a _;change(memory(Yl y)a=memory x a);now rewrite E. Qed.
Lemma Yeur {F}(x y:state 64 F)tx:memory y=memory x ->YJI x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma Yeus {F}(x:state 64 F)tx:YJI x x tx.
Proof. intros a _;reflexivity. Qed.
End Qb4u.

Module Qb4v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QOX QazM QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj QazN QazP Qb0H Qb0I Qly QcL.
Local Opaque Yi guestAst evaluate.
 
Definition Yeut {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=
FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbE/\
YOl s tx floor log kbuf address prior(w2n rn) /\
Yss s log(w2n rn)(Yv6 s tx address prior) /\
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\YtQ s tx log/\
Yue s bs pl rows n bo arr tx log builder msg fence first L/\
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p).




 
Definition Yeuu(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):=
(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YJ) \/exists q,List.In q G/\YZ q b len.
 




 
Theorem Yeuv {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Ygl en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yx q<>Yx m) ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\YZ q b len) ->YB b len x ->memory fin x=memory en x) ->
Ygl fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\
Yue fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Gall:YcY fin stop owns(inners++items)).
{ apply(YkD en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,YB bs 80 x \/YB tx 72 x \/YB msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YB in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaR fin bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaR fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaR fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:Ygl fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YeZR en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(YwK fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yc0 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yx7 fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yx7 fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yx7 fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yx r) ->YaP s hp r ->
YZ r b len ->YB b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,Yf1 rws ptr<->Yf1 prior ptr) ->
Yx outer=address ->YmG s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
YZ r b len ->YB b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64)off:w2n i<YbE ->w2n log+YJ<=dimword 64 ->off+8<=32 ->
Yj t(YgQ log i)off=Yj s(YgQ log i)off.
Proof.
intros I Fit O;destruct(YxY log i I Fit)as(Ps&Es);unfold Yj;apply Keep;right;right;right.
unfold YB;rewrite Yq by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->Yj t tx off=Yj s tx off.
Proof. intros Fit O;unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by lia;lia. Qed.
Lemma rjk_afootW c r:YkS s log c hp r ->c<=YbE ->w2n log+YJ<=dimword 64 ->
YkS t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key&K8&st&A1&A2&B1&B2&Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
 
Theorem Yeuw rn o2 f2 w2:
FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=YbE ->
YOl s tx floor log kbuf address prior(w2n rn) ->
Yss s log(w2n rn)(Yv6 s tx address prior) ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->YtQ s tx log ->
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p) ->
Ygl t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->
Yue t bs pl rows n bo arr tx log builder msg fence first L ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yeut t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:YtQ t tx log).
{ apply(YeZi s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yc0 s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeLK s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+exact(rjk_afootW _ outer Keys Cap Fit).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qb4v.

Module Qb4w.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb4v QP5 QAZ QCF Qd5 QaI Qcr Qbs Qcl QbG QaA Qas QkU QaC QED Qts QcN QY Qak.
Import ListNotations.
Open Scope N_scope.

Theorem Yeux {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:
Ygl s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
YOl s tx floor log kbuf address[]0 ->
(forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab/\Yd6 s tab) ->
Yeut s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:YS bs pl rows count bo arr tx log builder fence first log YJ).
{ unfold YS,Yah,Ydi,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=Yea1 s bs pl rows count bo arr tx log builder msg fence first(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))Own Count Empty).
unfold Yeut;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj(N.le_0_l _)(conj Directory(conj(YeLi _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);exact Group.
- intros p(q&Bad&_);contradiction.
Qed.
End Qb4w.

Module Qb4x.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb4v QP5 QAZ QCF Qd5 QaI Qcr Qbs Qcl QbG QaA Qas QkU QaC QED Qts QcN QY Qak.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qb4w Qawv QaQ Qbt QaW Qbd QaH Qa5 QaO Qcp Qbb QGp QtN Qw2 QzD Qae.

Theorem Yeuy {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
YcV s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+YJ<=w2n address ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yj s tx 32=Word address ->Yan s address 24(n2w 0) ->
(forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab/\Yd6 s tab) ->
exists hp old fresh warm,Yeut s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybl s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yx outer))in Slot.
assert(address=Yx outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
destruct(YeL8 s hp outer(proj1(proj1 Group outer I))Zero)as(Row&Empty&Terminal).
assert(Dir:YmG s tx hp log kbuf outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
exists hp,old,fresh,warm;refine(Yeux s bs pl rows count bo arr tx floor log kbuf(Yx outer)builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y3Y s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));[lia|intros i Lt;lia|apply YeLS|intros r[]].
Qed.
End Qb4x.

Module Qb4y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM QaW Qbd QaQ Qbs Qar Qaz Qbb Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbt Qcl QaH QU Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEZ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W.

 

Import Qb4Y Qb4Z Qa5 Qas Qad Qio QcW QaA Qap QZ QJH Qae Qbb QaW.
Import Parameters.
 
Import Qb4a Qb4u Qb4Y Qb4t Qb4Z Q6H Qb4x Qb4v Qxw QcN QaH QaC Qts QZ Qaq QaA.
Definition Yeuz {F}(x:state 64 F)(log:word 64):=
FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbE)).
 
Definition YF4 {F}(x:state 64 F)(tx log address:word 64):=
Yeuz x log/\w2n tx+72<=w2n address/\w2n log+YJ<=w2n tx/\w2n address+88<=scratchStart/\
Yj x tx 32=Word address/\Yan x address 24(n2w 0) /\
forall off,List.In off[16;48;64] ->exists tab,Yj x tx off=Word tab/\Yd6 x tab/\w2n tab+88<=scratchStart.
Lemma Yev0 {F}(m after x:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaU after bs tx msg fence first owns ->YaZ after bs pl rows n bo arr tx log builder ->
YMi after tx log address ->YJI m after tx ->YJI m x tx ->
memaddrs x=memaddrs after ->Yeuz x log ->
YF4 x tx log address.
Proof.
intros Cover Own G(AF&LF&_&_&_&Slot& (Dm&Leaf) &Roots)Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,YB tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':YB tx 72 a \/journal_header m tx a)
by(destruct H as[In|Ha];[left;exact In|right;exact(Yeuo m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->Yj after tx j=Word tab ->off+8<=88 ->
w2n tab+88<=scratchStart/\Yj x tab off=Yj after tab off).
{ intros j tab off Ij Gj Off.
destruct(YeuM after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp&_&Lo&Hi&_).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->YB tab 88(tab+n2w o)%w)by(intros o O;unfold YB;rewrite Yq by lia;lia).
split.
- destruct(YeuN after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own
(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S&_).
rewrite Yq in S by lia;lia.
- unfold Yj;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->Yj x tx off=Yj after tx off).
{ intros off O;unfold Yj;apply K;left;unfold YB;rewrite Yq by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto)Slot ltac:(lia))as(AS&A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p&Gp&Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS&P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yd6 in*;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma Yev1 {F}(x y:state 64 F)tx log address:
YF4 x tx log address ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
YF4 y tx log address.
Proof.
intros((Z&J&C) &AF&LF&AS&Slot& (Dm&Leaf) &Roots)Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->Yj y tx off=Yj x tx off).
{ intros off O;unfold Yj;apply Low;rewrite Yq by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold Yeuz;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold Yj in*;rewrite Low;[exact Leaf|rewrite Yq by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p&Gp&Rp&PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yd6,Yj in*;rewrite Low;[exact Rp|rewrite Yq by lia;lia]|exact PS]].
Qed.
End Qb4y.

Module Qb4z.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)Y2M)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yev2 {F}(s t:state 64 F)op fuel r:
mapped s ->Ya s(strlit "op")op ->Yws YcH fuel op=true ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(YdAG dispatcher s P _ YcH _ M fuel op s t r Check Arg(reached_root _ _)eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YA3 f Checked))as K.
exact(eq_trans(Ybx key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
End Qb4z.

Module Qb50.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Import Qb4z Qaqw QXS ProtectedGlobal.
Example push_rollback_keys_checked:
forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qb50.

Module Qb51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QQz Q75 QhB Qbw QaU Qbq.
Local Opaque Yi guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


 


End ChildArm.
End Qb51.

Module Qb52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import QaD QfU QaL Qbe QaX Qb4 Qcm Qa4 Qdh QaJ Qps QAM QbB Qjo.
Local Opaque Yi guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,Yl y=Yl x ->J x ->J y.
 


 


End RollbackDriver.

Lemma Yb3h:driver=Dec(strlit "go")One(Const(n2w 1))(Seq Yca(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yev3 {F}(u:state 64 F)w:eval u Yar=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->Yao Yar u=true.
Proof.
intros G N C;unfold Yao;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
 
Theorem Yev4 {F}(s:state 64 F)p a:reached driver s p a ->
(p=driver/\a=s) \/(p=Seq Yca(Return(Const(n2w 0))) /\a=Yc4 s) \/p=Return(Const(n2w 0)) \/
(p=Yca/\driver_prefix s a) \/
exists x,driver_prefix s x/\Yao Yar x=true/\reached YV(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> &Px)|(x&Px&On&Rx)]]]].
+rewrite Yb3h in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _|-_=>cbn in H;injection H as<- end.
right;left;split;reflexivity.
+inversion C;subst.
*right;right;right;left;split;[reflexivity|constructor].
*right;right;left;reflexivity.
+inversion C.
+change(child_run(While Yar YV)a0 q u)in C;inversion C;subst.
*right;right;right;right;exists a0;split;[exact Px|split;[eapply Yev3;eassumption|apply reached_root]].
*right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue|-_=>destruct O as[E0|E0];subst end;
[|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(Y9p _ _ _ H)end].
eapply prefix_next;[exact Px|eapply Yev3;eassumption|eassumption].
+right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qb52.

Module Qb53.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import Qa0 QaX QLZ QhB QIe Qd1 Qh0 QmT Qb52.
Local Opaque Yi guestAst evaluate.
 
Theorem Yev5 {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,reached Ybv mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\
(Ya fin(strlit "go")(n2w 0) \/
(eval ep YkW=Some(ValWord(n2w 0)) /\reached Ybv mid YfL ep/\evaluate(YfL,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzR YHJ panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya4 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybv mid YHJ mid).
{ change(reached(If YzR YHJ panLang.Skip)mid YHJ mid).
eapply reached_child;[apply reached_root|exact(branch_run YzR YHJ panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq epilogue_call YYE)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybv mid YYE ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YYE in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep YkW)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(YbMM ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run YkW Ypc YfL ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qb53.

Module Qb54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw Q7x Qb51 Qb53 Qb52 Qayc QaX Qdh QaJ QaL QbB Qbe Qa4 QhB Qd1.
Local Opaque Yi guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YJ.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 


 


End DriverRollback.
End Qb54.

Module Qb55.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag QiV Q74 Qap QUy QhB.
Definition Yev6 {F}(s:state 64 F):=exists ev rec,Ybh s/\YF s ev/\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
End Qb55.

Module QoA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QnK QeH QfH QaR QbR Qad QZ QavR QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Definition Yx5:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)YxC)Yx5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yev7 {F}(start h t:state 64 F)lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yby h msg ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby t msg) /\
forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(YeGu start h t lower child msg rv Yx5 registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(proj1 Heat)as(hp&old&fresh&warm&Ptr&Al&High&_&_&_&MsgEnd&End&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(YGg h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
(path_mapped _ _ _ _ M At)Heat Ix Region Ptr Top Al(conj(N.le_refl _)High) (fun k I=>Keys k(or_intror I))Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QoA.

Module QP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Q74 Qeo QazJ QoA QBl QGi Qgl.
Definition Yev8 {F}(s t:state 64 F) :=
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).



Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))Yx5=true.
Proof. vm_compute;reflexivity. Qed.





Theorem Yev9 {F}(s t:state 64 F)ev base sp cap fp top r:
mapped s ->YH ev ->YF s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->

evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Yev8 s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+split.
*intros k In;exact(globals_check_sound k _(YvW k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*intros a Before;apply(YYb s t ev base cap sp rv M Fr Ev Base Sp Cap Room(proj2 Limit)ltac:(lia)Width Run a).
-- left;lia.
-- exact(Yp5 ev 16 a Fr ltac:(lia)ltac:(lia)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*pose proof(YdAO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _(YvW k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QP1.

Module QPh.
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
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Open Scope N_scope.
Definition YevA:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition YevB(p:prog 64):bool:=match p with
|panLang.Store e _=>match Yjn e with Some _=>true|None=>false end
|_=>false end.
Local Example helpers_checked:forallb(fun f=>
YeH f&&YmA f&&ev_stores_fit(params f)(Ynw f) &&
checked_frame_control YevB(arithmetic_reader 5)(Ynw f) &&
forallb(fun k=>globals_check k(routine_keeps_global k 3)(Ynw f))Yx5)YevA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YevC {F}(x z:state 64 F)f args body ls rt r ev:
Ydr YevA f=true ->mapped x ->YF x ev ->YH ev ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yev8(set_locals ls(dec_clock x))z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Fits) &Checked) &Keys).
pose proof(YDz x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Fits,Checked,Keys.
destruct(YcF x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros k InK;exact(globals_check_sound k _(YvW k 3)body(proj1(forallb_forall _ _)Keys k InK)en z _(proj1 M)Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y2x body en P(proj1 M)YevB(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Yc2 body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(YbQ 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[YevB]in Good;try discriminate Good.
destruct(Yjn e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YB3 _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(Yz8 _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yak _ _ Closed body en _ _(proj1 M)Keep(Yac _ _ _ _ At)))as G.
rewrite(YdAg u e k ev dst Off(eq_trans G Ev)Dst).
apply(YcLs ev a(w2n k)(flatten val)Record).
*rewrite<-LENGTH_length;exact(YeSe body en u(params f)e e0 k val Fits(QvN.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val).
*left;destruct Record;lia.
Qed.

Definition YevD f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem YevE {F}(x z:state 64 F)f args body ls rt r:
YevD f=true ->mapped x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yev8(set_locals ls(dec_clock x))z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,Yb5M f key/\~List.In key Yx5/\YeH f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcF x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5K key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End QPh.

Module Q9o.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qgy Q74 Qbp Qary.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag QiV Q74 QP1 QoA QFF Q5Z QcJ QaR.
Lemma YevF {F}(s t:state 64 F)child rec err ret:
mapped s ->Ybh s ->YF s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return ret),t) ->Yev8 s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(YnI s t child rec err ret Yq3 handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
split;[intros k In;apply Keys;cbn in*;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom&Top&_);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.



Lemma YevG {F}(p:prog 64)(s t:state 64 F)r
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop) (watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yev8 s t ->evaluate(p,s)=(r,t) ->
Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(Keys&Words)Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_&_&Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Q9o.

Module Q0K.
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
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Open Scope N_scope.
Import QbF QPh Qeo Qf4 Q9o Qb55 QqL Qbu Qaf.
Inductive finish_action:=finish_free|finish_local|finish_stack|finish_copy|finish_exception|finish_other.
Definition YzN f:=
if YevD f then finish_free else if Ydr YevA f then finish_local
else if bool_decide(f=strlit "stack_push")then finish_stack else if bool_decide(f=strlit "memcpy")then finish_copy
else if bool_decide(f=strlit "frame_exception")then finish_exception else finish_other.
Definition YevH {F}(x:state 64 F)args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\scratchStart<=w2n d.
Definition YevI {F}(x:state 64 F):=exists ev rec,YF x ev/\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Lemma YevJ {F}(x:state 64 F):Ybh x ->YevI x ->Yev6 x.
Proof. intros E(ev&rec&Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition YOk {F}(x:state 64 F)f args:=match YzN f with
|finish_free=>True
|finish_local=>exists ev,YF x ev/\YH ev
|finish_stack=>exists ev,YF x ev/\YH ev/\YdAH x ev
|finish_copy=>YevH x args
|finish_exception=>YevI x
|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_memcpy))Yx5=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YevK {F}(x z:state 64 F)f args body ls rt r:
mapped x ->Ybh x ->QJ.entry_call x f args body ls rt ->YOk x f args ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yev8(set_locals ls(dec_clock x))z.
Proof.
intros M Empty Enter;unfold YOk,YzN;destruct(YevD f)eqn:Rel.
{ intros _;exact(YevE x z f args body ls rt r Rel M Enter). }
destruct(Ydr YevA f)eqn:Helper.
{ intros(ev&Ev&Fr);exact(YevC x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev&Ev&Fr&base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hi&Lo&Floor&Order).
destruct(YCU x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(Yev9(set_locals ls(dec_clock x))z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(Same:body=Yh guestFn_memcpy).
{ unfold lookup_code in Look;rewrite YdOE in Look;destruct(_&&_)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _(YvW k 6)_(proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x))z r(proj1 M)Run).
- intros a Low;assert(Avoid:YdOF x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N&Bound&D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(YgR _(set_locals ls(dec_clock x))a(proj1 M)(YdOG x args _ ls rt a(proj1 M)Enter Avoid)
(Yh guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev&rec&Ev&Cur&Fr&Low&Gap)Run Flow.
assert(Quiet:YeH(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(YcF x z _ args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymy,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D Look)as(err&_&Arg& ->).
exact(YevF(set_locals ls(dec_clock x))z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Q0K.

Module QP6.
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
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Open Scope N_scope.
Import QbF QPh Qeo Qf4 Q9o Qb55 Qbu Qaf.

Import QU Qa86 QaDM QqL Q0K QaU.
Local Opaque evaluate Yi guestAst.
Definition YevL {F}(x:state 64 F)args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.

Lemma YevM {F}(x z:state 64 F)args body ls rt r:
mapped x ->QJ.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YevL x args ->YevH x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(YcF x z(strlit "memcpy")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Run Good)as(v& ->).
destruct En as(vs&Args&Look&_).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YdOE in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(D:Ya en(strlit "dst")d)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbhJ en z d n v M D Nn Run)as Len.
assert(Fit:YVM d<dimword 64)by(unfold YVM;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(YbGv en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.

Lemma YevN f:YzN f=finish_copy ->f=strlit "memcpy".
Proof.
unfold YzN;destruct(YevD f);[discriminate|];destruct(Ydr YevA f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End QP6.

Module QpP.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdP Qbw Qds Qip QJ Qaf Qao Qbq Qag QN Qa2 QfU QaU QDT.


Open Scope N_scope.
Import QhT QQ Qab Qaa Qbh.
Local Opaque evaluate Yi.


Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,Yy y=Yy x ->P x ->P y.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QhT.Ywu root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->Yhx root start P p f args.
Theorem YevO p:YeR leaf callee p=true ->ProofBatch0063.QhT.Ywu root start P p.
Proof.
induction p;cbn[YeR];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|]end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as<- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+injection Run as<- <-;exact(IHp1 A s _ u Left Own L Flow).
+exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K&B);apply ProofBatch0063.QhT.Ydi8;[exact same|exact K|auto].
- lazymatch goal with|- (match ?kind with _=>_ end)=true ->_=>
destruct kind as[[dst[handler|]]|]end.
+intro Check;discriminate Check.
+rewrite andb_true_iff;intros(L&K).
apply ProofBatch0063.QhT.YdiA;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K&Q);apply ProofBatch0063.QhT.Ydi9;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.

End Lexical.

Theorem YEc {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow:
mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.QhT.Ywu root start P q) ->
(forall q f xs,allow f=true ->YN q f xs ->Yhx root start P q f xs) ->
YeR leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaW r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.QhT.Ywu root start Lift root).
{ refine(YevO root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YQ q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At(Get x Mx B Live)E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At(Get x Mx B Live)En E Flow). }
intros r t Init E Flow.
exact(Get t(YQ _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))
(Plan start r t(lr0 _ _) (Pack start M eq_refl Init)E Flow)).
Qed.

Lemma YpL {F} root(start:state 64 F)p u q v:
lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End QpP.

Module Q9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnf Qak Qab Qao QN QT Qe2 QOQ Q75 QhB Qbw QdP Qbg Qag Qac QaU Qbq Qaa QG QQ QJ.
Open Scope N_scope.
Import QMu QhT QpP Qa2 Qbh Qab Qaa Qaf.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
Yhx root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.QhT.Ywu root start P h ->ProofBatch0063.QhT.Ywu root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.QhT.Ywu root start P(Assign Global k e).
Hypothesis store:forall de dv,YedZ(panLang.Store de dv)=true ->ProofBatch0063.QhT.Ywu root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->Yhx root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.QhT.Ywu root start P p) ->
YeR leaf(YEy finish_allow)q=true ->ProofBatch0063.QhT.Ywu root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
refine(YEc q s P leaf(YEy finish_allow)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(YpL _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(YpL _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(YbQ 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QhT.Ywu root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(Ydk _(YbQ 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))E).
Qed.
Theorem YevP:ProofBatch0063.QhT.Ywu root start P(Yh guestFn_finish_child).
Proof.
refine(checked_finish_phrase(YedY Yeda)_ _ return_finish_checked).
intros p Test;destruct(Yedb Yeda p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;
match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase Yeda h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YedZ]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Q9e.

Module Q9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxw QRM QQz QGX QMu Q0K QPh QEz Qbw Qbq QaU QaF QbF QU QN QT QJ Qaf Qab QQ Qoy QdB Qah QaC QkU QY QaJ ProtectedGlobal QP1 QoA QcR Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YevQ:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Ynw f))YevQ.
Local Example nonjournal_finish:forallb(fun f=>match YzN f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Q9e QhT Qa2 Qbl.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Q9J.

Module Q7y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAs QU QQ QG QT QN Qah Qa3 QP1 QoA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YevR {F}(call z:state 64 F)child rv:
mapped call ->Ya call(strlit "child")child ->
YH3(memory call)child 168 264 ->YH3(memory call)child 176 272 ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->Yev8 call z.
Proof.
intros M Child Ac St Run;destruct(YeYi call z child rv M Child Ac St Run)as(_&Words).
split;[|intros;apply Words]. intros k Member.
refine(YbG k _(Ybx k 12) (Yh guestFn_rollback_child_access)_ call z _(proj1 M)Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Q7y.

Module Qb56.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Lemma YevS {F}(s t:state 64 F)src rv:
Ya s(strlit "src")src ->Yj s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s/\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(YsZ s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply Ypb in Run;subst last;split;reflexivity.
Qed.
Lemma YevT {F}(s t:state 64 F)ev child src rv:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(YwM,s)=(Some(panSem.Return rv),t) ->
globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
pose proof(YaL9 _ _ _ _ _ _(Ydx s _ ev 96 Ev)Store)as Keep.
destruct(Ybj _ _ _ _ Store)as(L&Gl).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
assert(S:Yj u child 136=panSem.Word src)by(unfold Yj;rewrite Keep by exact Apart;exact Src).
assert(N:Yj u src 24=panSem.Word(n2w 0))by(unfold Yj;rewrite Keep by exact Header;exact Count).
destruct(Yql _ _ _ _ _ _ Tail)as(args&b&ls&sh&out&z&Args&Look&Call&End).
change(extra.OPT_MMAP(eval u)[Ygk 136;YkV 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(Ygk 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(YkV 136))as[srcv|]eqn:R;[|discriminate].
injection Args as<-;pose proof(YsZ u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:Ya entry(strlit "src")src)by(unfold Ya;reflexivity);
pose proof(YevS entry z src out B N Call)as[Same Keys]end.
apply Ypb in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem YevU {F}(s t:state 64 F)ev child logs src rv:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
Yj s child 88=panSem.Word logs ->Yj s logs 8=panSem.Word(n2w 0) ->
Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(YT6,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl&last&Read&Body& ->).
pose proof(YsZ s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&z&N&B& ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in*.
assert(Cl:Ya one(strlit "cl")logs)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsZ one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr&v&P&More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&w& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry Yaah=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq YrR YwM,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[YrR evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:Ya entry(strlit "child")child)by(unfold entry,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(YevT entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qb56.

Module Qb57.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY.

Import Qc0 Qba Qgn QaG Qa9Z Qa9b QJ Qaa.
Import QbF Qap Qdt QaP Qag QcD ProtectedGlobal QaO Qgs QLD QcK.
Definition YevV {F}(p tail:prog 64):=forall(s t:state 64 F)parent child ret,
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yi/\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\Ya u(strlit "child")child/\
globals t=globals last/\ globals u=globals s/\ (forall a,YAM parent a ->memory u a=memory s a).
Lemma YevW {F} i op q tail:List.In i[64;72;184;192] ->@YevV F q tail ->
@YevV F(Seq(YaLB i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Rest).
destruct(Ybj _ _ _ _ Put)as(L&G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
destruct(Next u t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu K Room Rest)
as(z&last&T&Mem&Cz&Ez&Chz&Gz&Gs&Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(YtD _ _ _ _ Put)as(v&V);destruct(Yw9 _ _ _ _ V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ydx s _ parent i Ev)V Put)as(_&_&Other).
apply Other,Sep,I.
Qed.
Lemma YevX {F} tail:@YevV F(YaLC tail)tail.
Proof.
do 3(apply YevW;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma YevY {F} tail:@YevV F(YaLD tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&_&Body& ->).
set(entry:=set_var Y75 v s)in*.
set(test:=If(Cmp Lower(Ygk 192)YaLA)(Assign Local Y75(Ygk 192))panLang.Skip).
change(evaluate(Seq test(YaLC tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(Yio test eq_refl entry _ _ Test). }
pose proof(Yf5 _(@Yg5 F)test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG:globals u=globals entry);exact Ev).
assert(ChU:Ya u(strlit "child")child).
{ unfold Ya;rewrite(Ybk(strlit "child")test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(YevX tail u last parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Test)C)Eu ChU Room Body)
as(z&fin&End&Mlast&Cz&Ez&K&Gz&Gs&Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qb57.

Module Q93.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY.

Import Qc0 Qba Qgn QaG Qa9Z Qa9b QJ Qaa Qap QZ Qdt QaO QaMe QLD Qb56 Qb57.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YAM parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
Yij(cells(YcNH child field handle count))(fun a=>~YAM parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yq by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yq by lia;lia.
Qed.
Theorem YevZ {F}(s t:state 64 F)parent child logs tab ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(YcNH child 88 logs 8)(memory s) ->holds(YcNH child 136 tab 24)(memory s) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\ (forall a,YAM parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:YaLI parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(YbNQ _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLJ _ _ _ _ _ G Kid Sep Merge)as(Gl&_&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaLG _ _ _ _ 192 Parent Ch Add)as(ps&cs&_&_&_&Other).
destruct(Ybj _ _ _ _ Add)as(Lw&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:Ya w(strlit "child")child)by(unfold Ya;rewrite Lw;exact Ch).
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First)Code).
destruct(YevY YT6 w t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Add)Cmid)Ew Kw Room Repay)
as(u&last&Finish&End&Cu&Eu&Ku&LastG&EntryG&Keep).
assert(Prefix:forall a,YAM parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:YvJ(fun a=>~YAM parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(YAM parent a));tauto. }
destruct(Y2Y _ _ _ _ W(collection_below_parent child 88 logs 8 parent ltac:(lia)ltac:(lia)Gap Room)Logs)as(_&Ptr&Len).
destruct(Y2Y _ _ _ _ W(collection_below_parent child 136 tab 24 parent ltac:(lia)ltac:(lia)Gap Room)Table)as(_&Src&Count).
destruct(YevU u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Q93.

Module QOz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAs QU QQ QG QT QN Qah Qa3 QP1 QoA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q93 QLD Qhz QaF Qap QaMe QaO QZ QY.
Definition Yeva {F}(call:state 64 F)(parent:word 64):=
exists child,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\
exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\
holds(YcNH child 88 logs 8)(memory call) /\holds(YcNH child 136 tab 24)(memory call).
Lemma Yevb {F}(call z:state 64 F)parent rv:
mapped call ->YF call parent ->YH parent ->Yeva call parent ->
evaluate(Yh guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->Yev8 call z/\Yj z parent 216=Yj call parent 216.
Proof.
intros M Parent Fr(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table)Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(YevZ call z parent child logs tab rv(proj1 M)Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in*;lia);cbn in*;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(Yp5 parent i a Fr);[cbn in I;lia|lia].
- apply(Yp5 parent 96 a Fr);lia.
Qed.
End QOz.

Module Qk1.
Import Base.
Import words.
Import panSem.
Import Qap QZ Qd3.
Open Scope N_scope.
Import Qa6.
Definition Yevc(child a:word 64):=exists i,List.In i[8;16;232] /\a=(child+n2w i)%w.
Lemma Yevd child rec a:YH child ->w2n rec+104<=w2n child ->
Yevc child a ->YeC child rec a/\w2n child<=w2n a.
Proof.
intros(_&Fit&_)Gap(i&I& ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(Ydn child i j ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq||reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qk1.

Module Qb58.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qco QhV QnM Qaxs Qaxu Qaxx Qa5 Qas QaE3 QaE4 QaH Qej Qec QgM QY Qac QbD Ql0 QarR QdA Qaq QfL QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qaks Qaxy Qaw9 QaI QCS Qfi.

Lemma Yeve {F}(s t:state 64 F)hp item index key value:
let r:=table_arrays_at item in let tab:=Yx item in
Ybe s hp item ->Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
evaluate(Yh guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,Yan s tab 24 count/\w2n index<w2n count/\
memory s(Yfl(array_order r)index)=Word leaf/\
key=(array_keys r+leaf*n2w(Qas.table_stride item))%w/\
memory s(YbO(array_nodes r)leaf(n2w 8))=Word value/\
Yb5(Yau item)(YZ item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Ybkh _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeP2 _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(YeIP s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qas.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qb58.

Module QGO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 QaH Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import Qaxz Qb58 Qaw9 QaI Qaks Ql0 Qb9 Qay0 Qae Qad QW2 Qab Qaq Qaxj Qaxf Qpv Qpq Qaxh QacS Qbd Qd5 QaR QaW Qbb QaA.
Definition Yjr {F}(en:state 64 F)bs tx msg owns(X:word 64->N->Prop):=
forall hp old fresh warm,Yo en hp ->List.Forall2(YaR en bs)(block_rows++[YaF])old ->
List.Forall2(YaR en tx)tx_rows fresh ->List.Forall2(YaR en msg)message_access_rows warm ->
YcY en hp owns((old++fresh)++warm) ->forall a,Yh9 bs tx msg((old++fresh)++warm)a ->
exists b n,X b n/\YB b n a.
End QGO.

Module Qb59.
Import QaA Qn6.
Import Base Classical.
Import words.
Import panSem.
Import QaI Qbj QaR QaW Qad Qbb Qbt Qb9 Qas QaH QU QbQ Qaq Qcj Qbs QGO Qd5 QRc Qdc QcF Qbd Qd2.
Open Scope N_scope.
Definition Yevf {F}(en:state 64 F)bs tx msg owns(P:list table_instance->Prop):=
forall hp old fresh warm,Yo en hp ->
List.Forall2(YaR en bs)(block_rows++[YaF])old ->
List.Forall2(YaR en tx)tx_rows fresh ->
List.Forall2(YaR en msg)message_access_rows warm ->
YcY en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem Yevg {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:
Y7 s bs tx msg fence first owns ->Yo s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yevf s bs tx msg owns X ->
(forall os fs ws,List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->
YcY s hp owns((os++fs)++ws) ->
forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yevf t bs tx msg owns X.
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)H Grow Dom Byte Cov Frame.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:YcY t stop owns((old++fresh)++warm)).
{ apply(YkD s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaR t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(Yhp t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(Yhp t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(Yhp t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem Yevh {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:
Y7 s bs tx msg fence first owns ->Yo s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yjr s bs tx msg owns X ->
(forall os fs ws,List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->
YcY s hp owns((os++fs)++ws) ->
forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yjr t bs tx msg owns X.
Proof.
apply(Yevg s t bs tx msg fence first hp stop owns
(fun group=>forall a,Yh9 bs tx msg group a ->exists b n,X b n/\YB b n a)).
Qed.
End Qb59.

Module Qb5A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q0K QPh QbU QbX Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh Qog QakF QakE QTG QvN QiA QbD QdW QbF Qhz Qe8.
Import alignment.
Import Qb2x QiC Qn6 QRc Qd5 Qbj QaI Qb9 Qa5 QiD Q8f Qas Qes Qem QbR QX9 Qc7 QmQ Qaq Qaan Qe9 Qae QdV Qb59 Qbb Qbt Qbd QaW.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yevi(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst/\(forall hp,Yo s hp ->w2n dst+size<=w2n hp) /\
YeoO s bs tx msg owns dst size/\
YeoP s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem Yevj(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YF s ev ->YH ev ->Ya s(strlit "n")len ->
eval s(Yba(strlit "ev")216)=Some(ValWord cap) ->eval s(Yba(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Yevi s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(Yj t ev 144=Yj s ev 144/\Yj t ev 216=Yj s ev 216/\Yevi t dst(w2n cap)) /\(Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original).
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ydgn s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaN YI(Yh guestFn_set_retdata)s)as(k&Work).
destruct(Ydfx s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)
as(_&Keys&_&Keep).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Yp5 ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(Yzg s bs tx msg fence first hp owns Tables Ptr)as(old&fresh&warm&Block&Tx&Warm&Gr&Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((os++fs)++warm) ->
forall a,Yh9 bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YB in*;try lia;try(left;lia).
+destruct(proj1(proj1 G0 r I))as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
+pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold YU in Far;destruct Far;[right|left];lia. }
assert(C:YeoP t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(YeoQ s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top(N.le_refl _)Tables Separated ltac:(lia)_(Keys _)(Keys _)Dom Byte Outside).
intros h parts records zones idx D Name Ready(Saved&Written&IX)Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i).
{ pose proof Fr as(Floor&Roof&_);change(w2n Yz<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?Yq in*by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+intros h H;unfold Yo in Top,H;rewrite Top in H;injection H as<-;exact Fit.
+split;[|exact C].
exact(Yevg s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,YZ r b len ->YU dst(w2n cap)b len)
Tables Ptr(N.le_refl _)Dom Byte Separated KeepLookup).
- split;[split|].
+apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+destruct C as(h&parts&records&zones&o&f&ix&End&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Registered&_) &IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem Yevk(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YF s ev ->YH ev ->Ya s(strlit "n")len ->
eval s(Yba(strlit "ev")216)=Some(ValWord cap) ->eval s(Yba(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Yevi s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(Yevj s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Qb5A.

Module Qb5B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q0K QPh QbU QbX Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh Qog QakF QakE QTG QvN QiA QbD QdW QbF Qhz Qe8.
Import alignment.
Import Qb2x QiC Qn6 QRc Qd5 QaI Qb9 Qa5 QiD Q8f Qas Qes Qem QbR QX9 Qc7 QmQ Qaq Qaan Qe9 Qae QdV Qb5A Qb59 QGO Qj5 Qje Qhv Qaxj QbA Qcj Qdf Qbj.

Theorem Yevl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M(Tables&Catalog)Owned[H Top Al Grow BG TG Dom Byte Older]End Accounts Index.
pose proof Tables as(h&os&fs&ws0&Ptr&A&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold Yo in Top,Hh;rewrite Top in Hh;injection Hh as<-;exact End.
- split.
+refine(Yevg s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,YZ r b len ->YU hp size b len)
Tables H(proj1 Grow)Dom Byte _ _).
*intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
right;exact(proj2(proj2(YcA s hp _ _ _ _ Live Base Wide b len Seg))).
*intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r&b&len&I&Seg&C)]]];unfold YB in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&Limit);lia.
+pose proof Catalog as(h&parts0&records0&zones0&o&f&ix&Hh&D0&_&_&_&_&_&Name&_&_&Ready&_).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
assert(Rt:YaB t top ix).
{ refine(YeOA s t hp top ix Ready(proj1 Grow)Dom Byte _).
intros b len a Seg In;apply Older;pose proof(Yda s hp ix b len Ready Seg);unfold YB in*;lia. }
refine(Yeb1 s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as<-.
assert(Pieces:forall b n0,Yeo s hp dir parts records zones b n0 ->forall a,YB b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(Ync s hp dir parts records zones Dir b n0 Piece);unfold YB in*;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply Y2J|split]].
*exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Top(proj1 Grow)(or_introl eq_refl)Accounts Pieces).
*split.
-- intros b n0 a((q&length&Known&Lower&Upper) &Far)In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir)))q length Known);unfold YB in*;lia.
-- split;[exact Registered|split].
++intros b len Piece;left;exact(proj2(proj2(Ync s hp dir parts records zones Dir b len
(Ywn s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(Ya7 t top top r ix(YaQ _ _ _ R)(YaQ _ _ _ Rt));congruence).
subst r;left;exact(proj2(Yda s hp ix b len Ready Seg)).
Qed.
End Qb5B.

Module Q94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw Qxw QOX QazM QaO Q5c QgM QpO QX4 Qbz Qah Qay QlW QQ QkU QaC.
Local Opaque Yi guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:Yyy):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:Yh guestFn_rollback_child_access=Seq(YVo 168 264)(Seq(YVo 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition Yevm f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qah.entry_ok k Yevm)(functions guestAst) &&
Qah.keeps_key k Yevm(Yh guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
 


Import Qb0E QzD Qw2 Qd5.


 
End Q94.

Module Qb5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9J Qxw QEz QaC Qar Qap QP1 QoA QaF QQ Qah Qa3 QAs Q7y QOz Q93 Qog QbF Qhz QcR QT QN QlW QaU QaJ QkU QaA QU QaO QdB QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qak QG QakF QakE QTG Qbp Qad Qae Qb5B Qac.

Import QOX Qb0E Q94 Q8f Qat QaE.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Qb5C.

Module Qb5D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9J Qxw QEz QaC Qar Qap QP1 QoA QaF QQ Qah Qa3 QAs Q7y QOz Q93 Qog QbF Qhz QcR QT QN QlW QaU QaJ QkU QaA QU QaO QdB QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.









End Footprints.
End Qb5D.

Module Qb5E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9J Qxw QEz QaC Qar Qap QP1 QoA QaF QQ Qah Qa3 QAs Q7y QOz Q93 Qog QbF Qhz QcR QT QN QlW QaU QaJ QkU QaA QU QaO QdB QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qak QG QakF QakE QTG Qbp Qad Qae Qb5B Qac.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.



End Footprints.
End Qb5E.

Module Qb5F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxw QRM QQz QGX QMu Q0K QPh QEz Qbw Qbq QaU QaF QbF QU QN QT QJ Qaf Qab QQ Qoy QdB Qah QaC QkU QY QaJ ProtectedGlobal QP1 QoA QcR Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
|matched_access_case child rv:Ya s(strlit "child")child ->
YH3(memory s)child 168 264 ->YH3(memory s)child 176 272 ->
handled_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv))
|empty_merge_case ev rv:YF s ev ->YH ev ->Yeva s ev ->
handled_child_return s(Yh guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
|clear_retdata_case ev rv:YF s ev ->YH ev ->Ya s(strlit "n")(n2w 0) ->
handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv))
|grow_retdata_case ev len cap rv:YF s ev ->YH ev ->Ya s(strlit "n")len ->
eval s(Yba(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qa2.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint(s:state 64 F):=Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
|simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
|reuse_retdata_case ev len cap dst rv:YF s ev ->YH ev ->Ya s(strlit "n")len ->
eval s(Yba(strlit "ev")216)=Some(ValWord cap) ->eval s(Yba(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv))
|truncate_child_case child rv:Ya s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=Yaa(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
Yij(footprint s)(Yd0B tab nodes order cap)) ->
(forall u,evaluate(YVo 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=Yaa(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\Yij(footprint s)(Yd0B tab nodes order cap)) ->
placed_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qb5F.

Module Qb5G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxw QQz Qb51 Q75 QhB Qd1 QcR Qbq Qaa Qac QQ QT QN QJ Qbw Qao Qaf QaA Qar QaC Qb53 Qayc Q7x Qb55 Qb5F Q9J Q0K QbI QbF QaX Qab QU QY Qdh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End Qb5G.

Module Qb5H.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Import Qb4z Qaqw QXS ProtectedGlobal.
Import Qb50 Qb54 Qb52 Qxw Qb51 Qb53 QhB Qd1 Qayc QbB Qbe Qa4 Qb4 QaL QaX Qgw.
Definition Yevn {F}(s:state 64 F):Prop:=exists op ev rec,
eval s Yaq=Some(ValWord op) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya3 s ev rec/\
((exists fuel,Yws YcH fuel op=true) \/95<=w2n op<=127).
Import Qb5G QbF QbI.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YJ.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.


End DriverRollback.
End Qb5H.

Module QwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import Qa0 QaX QLZ QhB QIe Qd1 Qh0 QmT Qb52.
Local Opaque Yi guestAst evaluate.
 

Import Qb53.

 
Theorem Yevo {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,reached Ybv mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\
((Ya fin(strlit "go")(n2w 0) /\evaluate(Ypc,ep)=(None,fin)) \/
(eval ep YkW=Some(ValWord(n2w 0)) /\reached Ybv mid YfL ep/\evaluate(YfL,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzR YHJ panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya4 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybv mid YHJ mid).
{ change(reached(If YzR YHJ panLang.Skip)mid YHJ mid).
eapply reached_child;[apply reached_root|exact(branch_run YzR YHJ panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq epilogue_call YYE)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybv mid YYE ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YYE in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep YkW)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(YbMM ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run YkW Ypc YfL ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End QwA.

Module Qb5I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxw QQz Qb51 Q75 QhB Qd1 QcR Qbq Qaa Qac QQ QT QN QJ Qbw Qao Qaf QaA Qar QaC Qb53 Qayc Q7x Qb55 Qb5F Q9J Q0K QbI QbF QaX Qab QU QY Qdh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5G QwA Qb53 QmT.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

 



End ChildArmRoot.
End Qb5I.

Module Qb5J.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)Y2M)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaqw QXS ProtectedGlobal.
Import Qb4z Qb50 Qxs Qb4D.

 
Theorem Yevp {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjT s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
YjT t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(YetN bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=Ya0 s op).
intros z r Exec Good.
pose proof(Yev2 en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold Yws in Static;destruct(Ygc op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Exec.
assert(Flow:YaW r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction).
destruct(Ys5 p en z ev rec fuel r Static M Fr(YhZ s en ev rec eq_refl Stack)Exec Flow)
as(S&K&W);split;[|exact S].
apply(YetM bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r(YY4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem Yevq {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjT s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
YjT t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
apply(YetN bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=Ya0 s(n2w b)).
intros z r Exec Good.
destruct(Ye3K b en z ev rec hp r Range eq_refl M Fr
(YhZ s en ev rec eq_refl Stack)H Max Exec Good)as(S&Keys&Words).
split;[|exact S].
pose proof(YbtH b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(Ygc _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(YbG key(preserves_key key 8)(Ybx key 8)
(QXS.push_leaf b)_ en z r(proj1 M)Exec).
cbn[QXS.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(YetL s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qb5J.

Module Qb5K.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Import Qb4z Qaqw QXS ProtectedGlobal.
Import Qb50 Qb54 Qb52 Qxw Qb51 Qb53 QhB Qd1 Qayc QbB Qbe Qa4 Qb4 QaL QaX Qgw.
Import panLang.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo Qcg Qoy Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs QRR Qak QVC Qu5 Qb3t Qb3u Qi5 Qb45 Qb44 QoH Qtn Qzm QadI Qba.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QbX Qrg QhB Qkn QaM Qce Qah Qay Qh0 Qa0 QbL Qbf Qd1 QaD Qpk Qb5H Qb5I QmT QIC Qcu QIe Qb5G QwA Qb53.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YJ.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

 


End DriverRollbackReturn.
End Qb5K.

Module FlooredDriverReturn.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Import Qb4z Qaqw QXS ProtectedGlobal.
Import Qb50 Qb54 Qb52 Qxw Qb51 Qb53 QhB Qd1 Qayc QbB Qbe Qa4 Qb4 QaL QaX Qgw.
Import panLang.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo Qcg Qoy Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs QRR Qak QVC Qu5 Qb3t Qb3u Qi5 Qb45 Qb44 QoH Qtn Qzm QadI Qba.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QY Q8x QbD Qam Qcx Qak.

Import Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ Qrg QhB Qkn QaM Qce Qah Qay Qh0 Qa0 QbL Qbf Qd1 QaD Qpk Qb5H Qb5I QmT QIC Qcu QIe Qb5G QwA Qb53 Qb4z Qb50 Qxs Qb4D QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QrX QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QaC QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX.

Import Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 Qjh Qzu QNw QkU QPm QNN QO7 QQr QSD Qayd QHy QED QDy QCF QtN Qd1 Qayc QQy QO2 QOi QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qxw QEz Q7x Qb4C Qxs Qb4D Qb5J Qb5K QwA.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>YjT x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YJ.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

 
Theorem Yevr root(start a b:state 64 F):
mapped start ->reached root start Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached Ybv a YfL ep ->
P ep ->evaluate(YfL,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep/\P ep/\evaluate(Ypc,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(Yevo a b Done Run)as(ep&_&Epi&Br).
pose proof(YetP a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop&RootRun)|(_&ArmSite&Arm)];[left;exists ep;exact(conj(YQ _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

 
Theorem Yevs(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s YA a ->evaluate(YA,a)=(None,b) ->
~Yevn a ->P a ->P b) ->
(forall a ep fin,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfL ep ->P ep ->evaluate(YfL,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep/\P ep/\evaluate(Ypc,ep)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep/\P ep/\evaluate(Ypc,ep)=(None,fin) /\Yl y=Yl fin).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)
by(intros x y E;exact(YY4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,Yl y=Yl x ->G x ->G y).
{ intros x y E[Px|(ep&fin&Me&Pe&Rr&Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(YdCM P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(YbMU driver s x y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(Yevr driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep&Me&Pe&Rr)|Pf].
+split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)(YbMM ep fin Rr))as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=Ybm(Ya5 x)pc)in*.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(Yevn a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
+exact(Yevp a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body).
+rewrite<-(n2w_w2n op)in Fetch.
exact(Yevq a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec(w2n op)lo
Before After La Range Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module Qb5L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qag Qac QT QN Qa5 QcL Qas QaH Qaq QZ Qah Qax Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 QbZ QbF Qeh Qxk QQ Qab Qay QFn Qaj Qb7 QaL Qap QY Qad QG QJ Qaa Qayn Qb0N Qxw Qbp Qts QaI Qae QaC.
Local Opaque Yi guestAst evaluate.
 
Definition Yevt(key:mlstring):bool:=
forallb(Qah.entry_ok key Yeae)(functions guestAst) &&Qah.keeps_key key Yeae Ymy.
Example start_key_checks:Yevt journal_key=true/\Yevt(strlit "journal")=true/\
Yevt(strlit "journal_cap")=true/\Yevt(strlit "bs")=true/\Yevt(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yevu {F}(s t:state 64 F)child rec ret key:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS child ->YjL s child ->Yevt key=true ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold Yevt in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdA9 s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(YdA9 s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@Yy F)Res)as R.
assert(KG:forall k,Qah.keeps_key k Yeae Ymy=true ->forallb(Qah.entry_ok k Yeae)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(Yap _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb&Cb).
destruct(YJD before last rec ret Cb Tail)as(Gl&_).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem Yevv {F}(x y:state 64 F)child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS child ->Ybh x ->YjL x child ->
Yevt key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),Yap3 in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yy y=Yy z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(Yevu en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End Qb5L.

Module Qb5M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM Qbd QaQ Qbs Qar Qaz Qac Qay QQ QG QN QT QJ Qaf QY Qbt Qcl QU Qb2 QEZ Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qa5 Qas Qad Qio QcW Qap QJH Qae Qbb QaW Qb4a Qb4u Qb4Y Qb4t Qb4Z Q6H Qb4x Qb4v Qxw QcN QaH QaC Qts QZ Qaq QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Import Qag Qac QT QN Qa5 QcL Qas QaH Qaq QZ Qah Qax Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 QbZ QbF Qeh Qxk QQ Qab Qay QFn Qaj Qb7 QaL Qap QY Qad QG QJ Qaa Qayn Qb0N Qxw Qbp Qts QaI Qae QaC.
Local Opaque Yi guestAst evaluate.
Import Qb4v QP5 QAZ QCF Qd5 QbG QkU QED Qts Qb4w Qawv Qcp QGp QtN Qw2 QzD Qayn Qjy Qcn Qde QcL QcR QzB Qgy QnO Qd3 Qxi Qeh Qxk QFn QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul Qpc QKB QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qt9 QiA Qoa Qki Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad Qlw QeX Qej Qec QY QdT Qqu Qa3 Qbu Qdv.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QrX QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QaC QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QOX QazM QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj QazN QazP Qb0H Qb0I Qly QcL Qb4y Qb5L Qb4x Qb0N Qayn Qb4v.

 
Lemma Yevw {F}(x:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
YcV x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
YF4 x tx log address ->
exists hp old fresh warm,Yeut x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z&J&C) &AF&LF&_&Slot&Leaf&Roots).
exact(Yeuy x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia)Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp)end)).
Qed.

 
Lemma Yevx {F}(x y head:state 64 F)child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS child ->Ybh x ->YjL x child ->
evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->
YF4 x tx log address ->YF4 head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj&Cl&Cc&_&_).
pose proof(Yeef x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm&_&_&Dom&_).
assert(Sy:YF4 y tx log address).
{ apply(Yev1 x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(Yevv x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(Yevv x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(Yevv x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(Yev1 y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal(@globals 64 F)Fr)).
- exact(f_equal(@memaddrs 64 F)Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Fr)).
Qed.
End Qb5M.

Module QpV.
Import QhB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import Qcg Qoy Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs Qcu.
Import Qxs Qb4y FlooredDriverReturn Qb5J Qb5H QmT Qd1 QIe QaC Qb4C Qb5M Qb4v QcW Q5q Qar.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Yg1(x:state 64 F):=YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition Yevy(x:state 64 F):=Yg1 x \/
exists ep fin,mapped ep/\Yg1 ep/\evaluate(Ypc,ep)=(None,fin) /\Yl x=Yl fin.

Lemma YxP(x y:state 64 F):Yl y=Yl x ->Yg1 x ->Yg1 y.
Proof. exact(YY4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma Yevz(x y:state 64 F):Yl y=Yl x ->Yevy x ->Yevy y.
Proof.
intros E[L|(ep&fin&M&P&Run&Same)];[left;exact(YxP x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma Yew0(head:state 64 F)owns:
YaU head bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->YF4 head tx log address ->Yg1 head.
Proof.
intros T Cover Low Seed.
pose proof(YAL head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yevw head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)
as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
exists nil;split;[|apply YetG].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma Yew1(a out:state 64 F):
mapped a ->evaluate(YA,a)=(None,out) ->Yg1 a ->
(~Yevn a ->Yg1 out) ->Yg1 out.
Proof.
intros M Body La Other.
destruct(classic(Yevn a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
- exact(Yevp a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite<-(n2w_w2n op)in Fetch.
exact(Yevq a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec(w2n op)lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End QpV.

Module Qb5N.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.

Import Qb4I QpV Qb4D Qxs QCs Qb5H.
Theorem Yew2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
Y7 s bs tx msg fence first owns ->Ycj s ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~Yevn s -> ~Yesp op ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo t) ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call(hp&os&fs&ws&H&A&Max&_) (ev&rec&Fr&Small&Gap&Stack)Live Other.
apply(Yew1 bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(Yesp op))as[Price|No];[|exact(Other Miss No)].
assert(Check:YRz(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(YRz(n2w(w2n op))=true);apply Yetb.
destruct Tail as[Swap|[Data|[([|] &E)|([|] &E)]]];unfold YFl,YKz in*;lia. }
destruct(YFu s t ev rec hp op(or_introl Price)Fetch M Fr Small Gap Stack H Max Call)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
pose proof(YRC s t(w2w op)M Fetch Check Call)as J.
apply(YetL s t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qb5N.

Module Qb5O.
Import QaF QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.

Import Qb4I QpV Qb4D Qxs QCs Qb5H.

Import Qi5 Qb43 QQZ QVC Qb3t Qb3u QRR Qak Qb5N.

 
Lemma Yew3 f cost:
YrE f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qb4I.rollback_counter_keys=true.
Proof.
unfold YrE;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem Yew4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
Y7 s bs tx msg fence first owns ->Ycj s ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~Yevn s -> ~YeJ s op ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo t) ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(Yew2 s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(YeJ s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev&rec&Fr&Low&Gap&St).
apply(YetN bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
Before After s t(w2w op)ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other&Active&Short)].
- assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&message&flag&Static)].
- exact(YesO(Ya0 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YesG(w2n op)(Ya0 s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)). }
split;[exact(YxP bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(Ya3(Yl z)ev rec);now rewrite Same.
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
set(en:=Ya0 s(w2w op))in*.
set(Q:=fun x:state 64 F=>YPQ s x ev rec/\
forall k,List.In k Qb4I.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(Yesi ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good).
- intros x y E(C&K);split;[exact(Ye3W s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&K)Entry Body End;split.
+exact(Yesj s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+intros k In;destruct Entry as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybx k 7 f(proj1(forallb_forall _ _)(Yew3 f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x))y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack&Keys&Words) &Journal);split;[|exact Stack].
apply(YetM bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
Before After en z dispatcher r(YxP bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live)Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qb5O.

Module Qb5P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import Qcg Qoy Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs Qcu QbB.
Definition Yew5 {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre/\Yao Yar pre=true/\Yl a=Yl(dec_clock pre) /\
clock b<=clock pre/\ clock a<=clock pre.

Theorem Yew6 {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre/\Yao Yar pre=true/\x=dec_clock pre) ->reached driver s YV x ->evaluate(YV,x)=(None,y) ->
source_work YI YV x=Some j ->lower<=clock y ->Live x ->
Result y/\(Yao Yar y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaN YI driver s)as(k&W).
destruct(YahX s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s Yca u ->Result u ->(Yao Yar u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YA5 _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl)))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (YaxJ s));[exact(Rf s(Yc4 s)eq_refl R0)|intros _;exact(Lf s(Yc4 s)eq_refl L0)].
Qed.

 
Theorem Yew7 {F}(s t:state 64 F)rv lower(G P R:state 64 F->Prop):
let L:=fun u=>(G u/\Ycj u) /\P u in
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall x y,Yl y=Yl x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) ->
(forall x,G x ->exists hp,Yo x hp/\w2n hp<=w2n Yz) ->
(forall x y hp,reached driver s YA x ->evaluate(YA,x)=(None,y) ->Yo x hp ->
(forall k,List.In k Yiy ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Yew5 s a b ->L a ->(G b/\R b) /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
YeJ a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t/\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y)
by(intros x y E(A&B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E((A&ev&rec&Fr&Low&Gap&Stack) &B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y)ev rec);now rewrite E]]]]. }
apply(Yew6 L(fun x=>G x/\R x)s t rv lower Lf EndFrame Start(conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j(pre&Prefix&On0& ->)At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YbMU driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time(ex_intro _ pre(conj Prefix(conj On0(conj Frame(conj(N.le_trans _ _ _ ClockBound(N.le_sub_l _ _))MidClock))))) (Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+intro On;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(YeJ a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga&ev&rec&Fr&Low&Gap&St) &_). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya3 out ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YFu a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qb5P.

Module Qb5Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qd1 Qwb QIe Qb4 Qh0 QLZ QhB Qpk QoR Qak QmT Qa0 QaX QU QY Qaut QcW Qbp QaA Qar QbR QacS Qtc Qad Qa3 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yew8 {F}(mid fin:state 64 F):
Ya mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qd1.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid) ->
eval mid YkW=Some(ValWord(n2w 1)) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,Yl ep=Yl mid/\evaluate(Ypc,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If YzR YHJ panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzR=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya4 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as(ep&Epi&Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep YkW=Some(ValWord(n2w 1)))
by(change(eval(Yl ep)YkW=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YYE in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qb5Q.

Module Qb5R.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbp QAn QcW QaA QacS Qs7 Qb1 Qar QbR Qtc QQ.
Open Scope N_scope.

Import Qaut Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j.

 

Theorem Yew9 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index IndexS.
split.
- exact(YHg s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YeuP s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qb5R.

Module Qb5S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QCQ Qb1 Qez Qtc QaA QcW QgD QacS Qas Qdc Qcj Qbt Qcl Qbs QaW Qbb Qbd QaQ Qar Qaz QY QU QN QT QJ Qaf QQ QG Qad Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qauv Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R.

 

Theorem YewA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaF]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdP s hp owns(old++fresh))
by(eapply YczD;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->YdP s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yav owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YpQ s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd4w s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd4w s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YeuD s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qb5S.

Module Qb5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qauv Qez Qar Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs QaW Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEY Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5S.

 

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.


Definition query_owned(addr:word 64):=
w2n addr+20<=dimword 64/\forall a,Ycy addr 20 a ->exists b len,owns b len/\YB b len a.



Definition YSK ceiling(s:state 64 F):=
YaU s bs tx msg fence first owns/\
YnG s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma YewB ceiling(s t:state 64 F):
Yl t=Yl s ->YSK ceiling s ->YSK ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaU(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YeuC s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.




Theorem YewC ceiling(s t:state 64 F)addr:
mapped s ->YSK ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->YSK ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YewB ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))
by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YewA ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm&Final&_).
exact(YewB ceiling fin t Exit(conj Warm Final)).
Qed.


Theorem YewD ceiling(s t:state 64 F)addr ret:
mapped s ->YSK ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YSK ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YewB ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))
by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YewA ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm&Final&_).
exact(YewB ceiling fin t Exit(conj Warm Final)).
Qed.


End CatalogMessageMarks.
End Qb5T.

Module Qb5U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtc QmQ Qez Qje QdV Qdf Qe9 Qh5 Qd7 QbR QacS QS1 Qcj QcW QaA Qb1 Qar Qas Qdc Qa5 Qaq Qad Qbt Qcl Qbs QaW Qbb Qbd QaQ QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import Qaus Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T.

 

Theorem YewE {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(packet protected:word64) (size bytes:N):
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yo in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:YdP s hp owns(os++fs)).
{ apply(YczD s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(YpQ s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YZ r b len ->YB b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(Yha _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:YnA s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:YnA s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(YeBz s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh
Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yeo s hp directory parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1(proj1 Reads)b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
destruct(proj1(proj2 Ix)hp old fresh Ptr Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(IndexReady:YaB t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(YfF s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2(proj1 Reads)item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:YaB t hp sitem).
{ pose proof SReady as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(YfF s t hp hp _ _ _(table_lanes sitem)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(Ypj s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(Yetv s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold Yo in H';unfold Yo in Top;
rewrite Top in H';injection H' as<-;
destruct(YpQ t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(Yeu6 s t hp hp directory parts parts records zones(w2n fence)item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End Qb5U.

Module Qb5V.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbp QAn QcW QaA QacS Qs7 Qb1 Qar QbR Qtc QQ.
Open Scope N_scope.

Import Qaut Qb4V Qb5R Qb5T Qb5U.
Theorem YewF {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(Yew9 s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first(w2n fence)owns).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtc QmQ Qez Qje QdV Qdf Qe9 Qh5 Qd7 QbR QacS QS1 Qcj QcW QaA Qb1 Qar Qas Qdc Qa5 Qaq Qad Qbt Qcl Qbs QaW Qbb Qbd QaQ QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import Qaus Qb4V Qb5R Qb5T Qb5U.
Theorem YewG {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(YewE s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index Storage
ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End Qb5V.

Module Qb5W.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qbj QaR Qyk QaI Qbb QaH QY Qa5 Qas QbA Qad Qje QmQ Qem QbR QQ.
Open Scope N_scope.

Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma YewH base specs rows:
List.Forall2(YaR s base)specs rows ->List.Forall2(YaR t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold YaR,Yan,Yj in*;now rewrite Dom,Mem.
Qed.
Lemma YewI hp r:YaB s hp r ->YaB t hp r.
Proof.
intros(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma YewJ hp owns rows:YcY s hp owns rows ->YcY t hp owns rows.
Proof.
intro Rows;apply(YkD s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.

Theorem YewK bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->
(forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Y7 s bs tx msg fence first owns ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Y7 t bs tx msg fence first owns/\YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds)
(hp&parts&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads).
assert(PtrKeep:forall p,Yo s p ->Yo t p).
{ intros p P;unfold Yo;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply YewH;assumption|apply YewJ;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply YewH;assumption|apply YewJ;assumption|apply YewI;assumption|rewrite Index;assumption].
+refine(YeFW s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready(YewI _ _ Ready)).
intros;now rewrite Mem.
+refine(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte(PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl)_ _).
*apply Keys;right;right;right;left;reflexivity.
*intros;now rewrite Mem.
+intros r I Case;apply YewI,Strong;[exact I|].
unfold Yj in Case|- *;now rewrite Mem in Case.
Qed.
End Preservation.
End Qb5W.

Module Qb5X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qd1 Qwb QIe Qb4 Qh0 QLZ QhB Qpk QoR Qak QmT Qa0 QaX QU QY Qaut QcW Qbp QaA Qar QbR QacS Qtc Qad Qa3 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb5Q Qb5W QaR Qyk.
Theorem YewL {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->Y7 s bs tx msg fence first owns ->
YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Ya s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qd1.epilogue_call,s)=(None,ep) ->Yl ep=Yl s) ->
eval s YkW=Some(ValWord(n2w 1)) ->evaluate(Ybv,s)=(None,t) ->
Y7 t bs tx msg fence first owns/\YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling/\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(Yew8 s t Done Epi Kind Run)as(ep&Frame&Finish).
assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(YNS _ _ Finish)(f_equal(@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Ypc=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(Yap k(fun _=>false)_(Ypc,ep)(proj1 Me)K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(YewK s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T&C).
exact(conj T(conj C Mem)).
Qed.
End Qb5X.

Module Qse.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav0 Qav4 Qav6 QavE Qcc Qez Qb1 Qar QBA Qe3 Qfc Qf8 Qjs QDQ Qacd Qacc QaiQ QY Qbn QbZ QbO Qbv QaL Qa8 QbV Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavM QavN QavO QavS QaF Qau Qbi QQb QaA QcW QbG QEY Q5q QavJ Qtc QaH Qks Qyh QiW QlI QZ QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import QavU Qmb Qan Qa8 QaV QavV Qap QavR QaF QBD Qdk Qae QavW QaM Qavo QfP Qb5 QnS Qrr Qavb Qaw3 Qaw4 QacS QaJ QaX Qyk QaR QAS Qb5X Qh0 Qak.
Definition YewM {F}(s:state 64 F):=
eval s YkW=Some(ValWord(n2w 1)) /\(eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(Yba(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End Qse.

Module Qb5Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QEo Qb5V Qb5T Qh5 QbR Qar Qap.
Example stack_helpers_keep_storage_index:
forallb(preserves_key(Yag true)7)Y2M=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YewN {F} stmt(s t:state 64 F)fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaW r ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(Yag true)=FLOOKUP(globals s)(Yag true)).
assert(Frame:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(Yup stmt s P Frame _(YoW stmt s P Frame YcH _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybx(Yag true)7 f
((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(YA3 f Check))
vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Prior).
Qed.

Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YSK bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.






End PairedStack.
End Qb5Y.

Module Qb5Z.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaG QaK Qa0 QaB Qq4 QU QaYE QkZ Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qay QPl QmK QQ QN Qag.
Definition YewO(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->
globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma YewP off e:off<72 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->
YewO(panLang.Store(Ycw5 off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ycw5 off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycw5 eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybj _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma YewQ g p q:YewO p ->YewO q ->YewO(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YewR p q:YewO p ->YewO q ->YewO(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya4 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.

Lemma YewS:YewO YcwA.
Proof.
apply YewQ;[apply YewR|apply YewQ].
- apply(YewP 56);[reflexivity|intros;eexists;reflexivity].
- apply(YewP 64);[reflexivity|intros;eexists;eassumption].
- apply(YewP 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YewT {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaD YcwA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YewS _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.

Lemma YewU {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(YsW,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
change(memory z target=memory s target);refine(proj2(YewT en z bs(n2w 1)target val B _ _ Body)).
- unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End Qb5Z.

Module Qb5a.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qbf Qb1W QaXH QaG QgY QaX3 QfS QaO Qgt QaUw Qhm.
Definition YewV(pl arr:word 64)(n:N)(a:word 64):Prop:=
a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n/\(a=(arr+n2w(16*j))%w \/a=Yqj arr j).
Definition YewW(pl arr:word 64)(n:N) (m:Yyy):heap_assertion.
Proof.
refine {|cells:=YewV pl arr n;holds:=fun h=>forall a,YewV pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma YewX pl arr(bs:word 64)n:
w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->
forall m,owned_below(YewW pl arr n m)bs.
Proof.
intros P A B m a[->|[->|(j&J& [->| ->])]];unfold Yqj;rewrite Yq;pose proof(w2n_lt bs);lia.
Qed.
Lemma YewY {F}(s t:state 64 F)pl arr n(bs:word 64):
memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->
YKw s pl bs ->holds(YewW pl arr n(memory s))(memory t) ->
memory t(pl+n2w 40)%w=Word(n2w n) /\YKw t pl bs.
Proof.
intros A N Bound(Room&rows&count&R&C&Small&After&Size&Values)Keep.
rewrite A in R;injection R as<-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,YewV pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr&len&P&L&Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End Qb5a.

Module Qb5b.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QbC QjY QdS QmK Qb5Z Qdq Qc1 Qaf Qfg Qaa QkH.
Definition YewZ:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route YewZ(YNH[declaration_tail;declaration_tail]YlG)YhJ Yzn.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yewa {F}(start s t:state 64 F)pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YhJ s ->follows_route YewZ YhJ s Yzn t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n pl ->
YaJ(w2n bs+72)(globals s) ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->YKw s pl bs ->
Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\YKw t pl bs/\YaJ(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front(hp&Ptr&Low&High)Pl Ntx Count Rows.
pose proof(YdO _ _ _ _ _ Path)as To.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&_& <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as<-.
assert(Fresh:evaluate(Qc1.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(YsW,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(YtI start s b lower M B Hit Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)Fresh)as(base&Hp&Ts&Stable&_&_&Keep).
unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as<-.
pose proof(YQ _ _ _ _ Fresh(path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(YewU b c bs a Mb(eq_trans Stable Block)ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Anc).
apply Keep;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(YbC _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->).
change(locals b=locals s);destruct(YbC _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity. }
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(YYt s c pl bs bs Rows(N.le_refl _));exact Cells|].
destruct(YNr start s b M B Hit Fresh)as(base&stop&_&_&Ts' &End&_&Fit&_).
rewrite Ts in Ts';injection Ts' as<-.
exists stop;split;[|lia].
destruct(YbC _ _ _ _ _ Anc Logic.I)as(vs&body&ls&rt&rv&mid&_&Look&Run&_& ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qa3.Ybx(strlit "heap_ptr")3(strlit "track_ancestor_access")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);exact End.
Qed.
End Qb5b.

Module Qb5c.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QjY QdS QmK Qb5Z Qc1 Qaf Qfg Qaa QkH Qgx Qdw Qb5 Qev Qdq QbC.
Definition Yewb(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _)_))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem Yewc {F}(start t:state 64 F)lower site:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(site=YoU \/site=YhJ) ->reached QG.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yo t hp/\w2n bo+88<=w2n hp<=w2n Yz.
Proof.
intros M B U P[->| ->]Site Cut;
eapply(YdK7 Yewb _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qb5c.

Module Qb5d.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QbC QjY QdS QmK Qb5Z Qdq Qc1 Qaf Qfg Qaa QkH Qb5c Qgx Qd0 Qb5a QCA Qb5b Qdw Qb5 Qev Qfr QeR.
Definition Yewd {F}(s:state 64 F)pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\YKw s pl bs.
Definition Yewe {F}(start:state 64 F)lower:=forall call(s t:state 64 F)pl bs n arr,
(call=Yj2 \/call=Ygr) ->reached QG.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->
w2n YG<=w2n pl ->Ybc start pl ->n<1073741824 ->Yewd s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(YewW pl arr n(memory s))bs ->
holds(YewW pl arr n(memory s))(memory t).

Local Lemma Yewf {F}(start:state 64 F)lower call s t pl bs n:
mapped start ->Yewe start lower ->(call=Yj2 \/call=Ygr) ->
reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YG<=w2n pl ->Ybc start pl ->n<1073741824 ->
Yewd s pl bs n ->YaJ(w2n bs+72)(globals t) ->Yewd t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block&Floor&Count&Rows).
pose proof Rows as(Room&arr&cnt&A&C&Small&After&Size&Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A(YewX pl arr bs n Room After Size(memory s)))as Keep.
destruct(YewY s t pl arr n bs A Count Bound Rows Keep)as(Ct&Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(Yap _ _(proj1 Qfg.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run);exact Block end.
Qed.
Definition Yewg:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route Yewg(YNH[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]YlG)YaV YhJ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yewh {F}(s:state 64 F)rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi&_&Gap&_&T);specialize(IH hi T);lia]. Qed.
Theorem Yewi input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start YhJ site ->Yewe start lower ->
exists pl bs n,Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\w2n YG<=w2n pl/\n<1073741824/\Yewd site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(YdO _ _ _ _ _ Path)as To.
destruct(Yqe input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)Visit)
as(pl&bs&bo&n&Block&Nibble&Front&Pl&Ntx&Count&Small&Bo&Before&Fit&Rows&lo&buf&stop&Lo&Stop&_&End&_&Tables).
pose proof(Yewh s _ _ lo Tables)as Below.
assert(Layout:Yewd s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(Yl6 _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path)as PlT.
pose proof(Yl6 _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path)as NT.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(Yj2,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(Ygr,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached QG.entry_call start Yjl c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached YoU a YhJ t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached QG.entry_call start YoU a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(YaE _ _ _ _ Rest);lia).
destruct(Yewc start a lower YoU M(Yae _ _ _ D)Prior Saved(or_introl eq_refl)Aroot Acut)as(ba&ha&B1&H1&L1).
destruct(Yewc start t lower YhJ M(Yae _ _ _ D)Prior Saved(or_intror eq_refl)Root Cut)as(bt&ht&B2&H2&L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yap _ _(proj1 block_output_name_checked)(Yj2,s)(proj1 Ms)eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as<-.
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)YaV _ _ _(proj1 Ms)eq_refl To)),Bo in B2;injection B2 as<-.
destruct(Yewf start lower Yj2 s a pl bs n M Calls(or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))First ltac:(pose proof(YaE _ _ _ _ Rest);lia)Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba&Fa&Ca&Ra).
assert(Test:evaluate(YC4,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit E1)E2))as Mb.
pose proof(Yf5 _ Yg5 _(proj2(proj2 history_prefix_shape))b c _(proj1 Mb)Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:Yewd c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(YYt a c pl bs bs Ra(N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(YbC _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,bs,n;split;[unfold Ya;rewrite PlT;exact Pl|split;[unfold Ya;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(Yewf start lower Ygr c t pl bs n M Calls(or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold Ya;rewrite<-Loc,PlT;exact Pl|unfold Ya;rewrite<-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qb5d.

Module QPB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa.
Definition YyJ {F}(s:state 64 F) :=
exists arr n j pl(base:word 64),
Ya s(strlit "ptxs")arr/\Ya s(strlit "i")(n2w j) /\j<n/\
YcjP s arr n pl/\Y8 s/\Yo s base/\w2n pl<=w2n base.
Definition Yewj {F}(s:state 64 F)arr n pl:=
YcjP s arr n pl/\exists hp,Yo s hp/\Y8 s/\w2n pl<=w2n hp/\w2n arr+16*n<=w2n hp.
End QPB.

Module Qb5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa QmY QaY Qan.
Definition Yewk:=Dec(strlit "ptxs")One(panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))Ycqf.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]YlG Yewk(Seq Yek Yfp).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yewl {F} k sh e q(s u:state 64 F):
child_run(Dec k sh e q)s q u ->exists v,eval s e=Some v/\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem Yewm {F}(start init:state 64 F):
mapped start ->reached QG.entry_call start(Seq Yek Yfp)init ->
exists s,reached QG.entry_call start Yewk s/\memory init=memory s/\globals init=globals s/\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\
forall pl arr,Ya s(strlit "pl")pl ->Yj s pl 32=Word arr ->Ya init(strlit "ptxs")arr.
Proof.
intros M R;destruct(YeF _ _ _ _ _ _ transaction_pointer_path(proj1 M)R)
as(s&At&p&mid& [= <-] &First&q&last& [= <-] &Second&_& <-).
destruct(Yewl _ _ _ _ s mid First)as(v&Read& ->).
destruct(Yewl _ _ _ _ _ last Second)as(i&_& ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(Ycg9 s _ _ _ _ Addr Cell Read)as ->.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import QPB.
End Qb5e.

Module Qb5f.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QbC QjY QdS QmK Qb5Z Qdq Qc1 Qaf Qfg Qaa QkH Qb5a QCA Qb5b Qdw Qb5 Qev Qfr QeR Qb5d QPB Qb5e.
Definition Yewn(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma Yewo {F}(start t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yewk t ->lower<=clock t ->Y8 t.
Proof.
intros M B U P Visit Cut;eapply(YkR Yewn start t Yewk lower);try eassumption;try reflexivity.
Qed.
Definition Yewp {F}(start:state 64 F)arr n pl:=exists t(bs:word 64),
reached QG.entry_call start Yewk t/\Ya t(strlit "pl")pl/\
Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr/\n<1073741824/\
w2n YG<=w2n pl/\w2n pl+136<=w2n bs/\w2n arr+16*n<=w2n bs/\YKw t pl bs.
End Qb5f.

Module Qb5g.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qbf Qb1W QaXH QaG QgY QaX3 Qd0 Qfg Qah Qaf QFf QaZ3 Qb1S QhQ Qb1V Qb1U Qb5f Qb5e.
Local Lemma Yewq input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yy6 t ->Ya t(strlit "si")si ->YhA start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeF _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YP _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
rewrite(Yl6 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }

unfold Ya in S;rewrite SiT in S.
destruct(YeF _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YJK,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbC _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(Yejh input ctxt s0 k v si D At S).
Qed.
Theorem Yewr input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->YhA start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached YiK en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yejm input ctxt s0 k en lower D U P ltac:(pose proof(YaE _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&_&Gap&Obj&_).
destruct(ProofBatch0075.Qb1W.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeF _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(Yewq input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(w& ->);destruct(YKK en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qb5g.

Module Qb5h.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qbf Qb1W QaXH QaG QgY QaX3 Qd0 Qfg Qah Qaf QFf QaZ3 Qb1S QhQ Qb1V Qb1U Qb5f Qb5e QcH QbC Qb1X Qb5g.
Fixpoint preserved_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a&&preserved_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b
|_,_=>false end.
Theorem YMB {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
preserved_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Yfb _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);
rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(YeG _(_,_)Safe);[eassumption|left;reflexivity].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y1X;exact Safe.
+destruct(Yl4 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y1X;exact Safe.
Qed.

Definition Yews:=spine_route Yewn Yas.
Local Example pointer_after_output:unique_route Yews Yewn Yas Yewk/\preserved_slot_route(strlit "pl")Yews Yas=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yewt input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yewk t ->lower<=clock t ->Ya t(strlit "pl")pl ->YhA start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeF _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
apply(Yewr input ctxt s0 k lower out pl D U P R);[pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia|].
unfold Ya in Pl|-*;rewrite<- (YMB _ _ _ _ _ _ _ Origin Slot(YP _ _ C _ _ R)Path);exact Pl.
Qed.
Theorem Yewu input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yewk t ->lower<=clock t ->Ya t(strlit "pl")pl ->Ybc start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeF _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
destruct(Yejn input ctxt s0 k out lower D U P ltac:(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia)R)as(p0&_&_&_&_&Nibble&_&Bind&_).
unfold Ya in Pl,Bind;rewrite(YMB _ _ _ _ _ _ _ Origin Slot(YP _ _ C _ _ R)Path),Bind in Pl;injection Pl as<-;exact Nibble.
Qed.
End Qb5h.

Module QCM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qb1L QCA QaM QZ Qv9 Qd0.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb1K Qb1d QFz QIU QmY Qd6 Qb1f Qb1k Qb1j Qf0 Qfr Qcc QWP Qb1l Q3i Qb1x Qfe Qfx Qlr Qbs Qb5g Qah5 Qah2 QaY Qbx QbV QLU QbC QOG QhQ Qdi Qb5h.
Definition Yewv:=spine_route YIh Yas.
Example beacon_payload_route:unique_route Yewv YIh Yas YaV/\
preserved_slot_route(strlit "pl")Yewv Yas=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YC0 input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->YhA start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(Yewr input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QCM.

Module Qb5i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qd1 Qwb QIe Qb4 Qh0 QLZ QhB Qpk QoR Qak QmT Qa0 QaX QU QY Qaut QcW Qbp QaA Qar QbR QacS Qtc Qad Qa3 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb5Q Qb5V Qb5T Qb4V Qab Qcu Qse Qoy QdB QDR QeG Qah QIe Qwb Qak Qb4 QaJ QaX QaL.



Local Example dispatch_keeps_storage_name:
keeps_key(Yag true)Yhh YA=true.
Proof. vm_compute;reflexivity. Qed.
End Qb5i.

Module Qb5j.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam.
Local Abbreviation pop_body:=(Yh guestFn_stack_pop).
Definition Yeww:=Eval vm_compute in match block_bound YI pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound YI pop_body=Some Yeww.
Proof. reflexivity. Qed.

 
Lemma Yewx {F} p(s t:state 64 F)r k:
YdAV p=true ->code s=Yi ->
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->source_work YI p s=Some k ->k<=1+Yeww.
Proof.
intros Check C Empty Run W;unfold YdAV in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code Yi(strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as<-;change(1<=1+Yeww);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(Ya4a _ _ _ pop_work_limit_checked en)as(j&J&Bnd);apply YaDQ in J;rewrite J in W.
pose proof(YdAU F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;
injection W as<-;change(1+(j+0)<=1+Yeww);lia.
Qed.
End Qb5j.

Module Qb5k.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam.
Local Opaque evaluate dispatcher Yi.
Definition Yewy(p:prog 64)(n:N):=forall F(s t:state 64 F)r k,
code s=Yi ->eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->Yaf r ->source_work YI p s=Some k ->k<=n.

Lemma Yewz f args tail ps b rt n:
FLOOKUP Yi f=Some(ps,(b,rt)) ->YdAT b ->Yewy b n ->
let call:=panLang.Call(Some(None,None))f args in
Yewy(Seq call tail)(1+YI call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite YaEV in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as<- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as<- <-;contradiction].
assert(Same:body=b)by(exact(Yai _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as<- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as<- <-.
fold call in W;rewrite(Ybb YI call)in W;unfold call in W;cbn[work_layer]in W.
unfold Yih in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(YaN YI b en)as(j&J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(YI call+(j+0)))=Some k)in W;injection W as<-;change(1+(YI call+(j+0))<=1+YI call+n);lia.
Qed.

Lemma Yex0 name sh e body n:
Yewy body n ->Yewy(Dec name sh e body)(YI(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as<- <-;contradiction].
rewrite<-Ybb in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in*end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as<- <-.
destruct(YaN YI body en)as(j&J);rewrite J in W;injection W as<-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.

Lemma Yex1 {F}(s:state 64 F)k:code s=Yi ->
source_work YI static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=Yh guestFn_require_not_static).
assert(L:lookup_code Yi(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply Yxk;vm_compute;reflexivity).
rewrite Ybb in W;cbn[static_check work_layer]in W;unfold Yih in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as<-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in*;destruct(evaluate(body,en))as[[o|]u];[destruct o|];
destruct(Ya4a YI body 15 eq_refl en)as(j&J&Cap);apply YaDQ in J;rewrite J in W;injection W as<-;change(1+(j+0)<=16);lia.
Qed.
Lemma Yex2 tail n:Yewy tail n ->Yewy(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite YaEV in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(YaN YI static_check s)as(j&J);rewrite J in W;pose proof(Yex1 s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as<-;change(1+j<=17+n);lia|].
destruct(YesK s u None C E)as(Same&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(Yba(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Yba(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(YaN YI tail u)as(h&H);rewrite H in W;injection W as<-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qb5k.

Module Qb5l.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam Qb5j Qb5k.

Fixpoint rejection_phrase_quote(fuel:nat)(p:prog 64):option N:=
if YdAV p then Some(1+Yeww)else match fuel with O=>None|S d=>
match p with
|Dec _ _ _ tail=>option_map(N.add(YI p)) (rejection_phrase_quote d tail)
|Seq(panLang.Call(Some(None,None))f args as call)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)
then option_map(N.add 17)(rejection_phrase_quote d tail)
else match FLOOKUP Yi f with Some(_,(b,_))=>option_map(N.add(1+YI call))(rejection_phrase_quote d b)|None=>None end
|_=>None end end.
Local Opaque evaluate dispatcher Yi YdAV.
Theorem Yex3 fuel:forall p price,rejection_phrase_quote fuel p=Some price ->
YdAT p/\Yewy p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(YdAV p)eqn:First.
1,3:intros[= <-];split;[exact(YdAW p First)|intros F s t r k C Zero Run _ W;exact(Yewx p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B);split;[exact(YesI _ _ _ _ R)|exact(Yex0 _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
- apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(YesL _ R)|exact(Yex2 _ _ B)].
- destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(YesH _ _ _ _ _ _ Fn R)|exact(Yewz _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition Yex4 op:=match Ygc op dispatcher with
|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem Yex5 {F} op(s t:state 64 F)r k quote:
Yex4 op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
source_work YI dispatcher s=Some k ->YdAS r/\Yl t=Yl s/\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold Yex4 in Check.
destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as<-.
destruct(Yex3 4 leaf n Q)as(Reject&Budget).
destruct(Yk4 _ _ _ Route s Arg)as(_&Eq&Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(YaN YI leaf s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qb5l.

Module Qb5m.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam Qb5l.
Definition Yex6 op:option N:=match Ygc op dispatcher with
|Some(route,Some(Raise ex e))=>Some(route+YI(Raise ex e))|_=>None end.
Definition Yex7 op:=match Yex6 op with
|Some n=>Some n|None=>Yex4 op end.
Local Opaque evaluate dispatcher Yi.
Lemma Yex8 {F} op(s t:state 64 F)r k quote:
Yex6 op=Some quote ->Ya s(strlit "op")op ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->source_work YI dispatcher s=Some k ->
YdAS r/\Yl t=Yl s/\k=quote.
Proof.
intros Check Arg Run Flow W;unfold Yex6 in Check.
destruct(Ygc op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as<-.
destruct(Yk4 _ _ _ R s Arg)as(_&Path&Grade);rewrite Path in Run;rewrite Grade in W.
rewrite Ybb in W;cbn[work_layer YjB]in W;injection W as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool;injection Run as<- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem Yex9 {F} op(s t:state 64 F)r k quote:
Yex7 op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
source_work YI dispatcher s=Some k ->YdAS r/\Yl t=Yl s/\k<=quote.
Proof.
unfold Yex7;destruct(Yex6 op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as<-;destruct(Yex8 op s t r k n D Arg Run Good W)as(No&Frame& ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(Yex5 op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qb5m.

Module Qb5n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import asm.
Import panLang.
Import Qak QaK QmT Qye Qbe Qdh Qpk QZ QaG Qh0 Qat QaE Qcm Qb4 Qc4.
Import lemmas.
Import Qbf Qqn QaP QbL QaD Qc7.
Definition YexA {F}(s:state 64 F):=exists pc size,
eval s(Yba(strlit "ev")0)=Some(ValWord pc) /\eval s(Yba(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma YexB {F}(s t:state 64 F)k:
YexA s ->evaluate(YfU,s)=(None,t) ->source_work YI YfU s=Some k ->
Ya t(strlit "done")(n2w 1) /\Yl t=Yl s/\(k=9 \/k=16 \/k=28).
Proof.
intros(pc&size&Pc&Size&Over)E W.
destruct(YahJ _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)];[split;[apply YaS|auto]|].
destruct(YahJ _ _ _ _ _ Next J)as[(-> & ->)|(h&More&H& ->)];[split;[apply YaS|auto]|].
destruct(YahK _ _ _ _ _ _ _ More H)as(v&z&g&P&Sel&Work& -> & ->).
change(eval s(Yba(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as<-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in*.
assert(Gr:eval en(Cmp NotLower(Var Local(strlit "pc"))(Yba(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:Ya en(strlit "pc")pc)by apply YaS.
assert(B:eval en(Yba(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _)Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite Ybb in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(YcX _ _ _ _ Sel)as(v& [= <-] & ->).
split;[apply YcJ;[discriminate|apply YaS]|split;[reflexivity|right;right;injection Work as<-;reflexivity]].
Qed.
Theorem YexC {F}(s t:state 64 F)k:
YexA s ->evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->YbS s t k.
Proof.
intros Ex E W;destruct(YahK _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YahQ _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
assert(B:YexA(Ya5 s))by(destruct Ex as(pc&size&P&S&Max);exists pc,size;auto).
destruct(YexB(Ya5 s)mid j B Sel J)as(Done&Same&Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qb5n.

Module Qb5o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import asm.
Import panLang.
Import Qak QaK QmT Qye Qbe Qdh Qpk QZ QaG Qh0 Qat QaE Qcm Qb4 Qc4 Qb5n.
Lemma YexD {F}(u fin:state 64 F)rest:
Ya u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u/\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(YeQ _ On)as(w&Guard&NZ&_).
cbn[Yar eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction NZ;reflexivity.
Qed.
End Qb5o.

Module Qb5p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import QG QiS QadK QBD QkU QaD Qdh Qbv Qg7 Qabt QgH QadL QadM Qaj Qai QbH Qab QA4 Qav QjW QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import QadN QoR Qd1 Qaw QaZ Qak Qat QaE Qc7 QmT QD1 QbS.
Lemma YexE {F}(s:state 64 F)w:
Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->
source_work YI Yd3e s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold Ya in A;rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change(source_work YI(Seq YFB(panLang.Return(Const(n2w 0))))s=Some 7).
assert(E:evaluate(YFB,s)=(None,s)).
{ unfold YFB;rewrite evaluate_eqn;cbn[evaluate_body];change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard;rewrite G;reflexivity. }
rewrite Ybb;cbn[work_layer];rewrite E.
rewrite<-Ybb.
assert(L:source_work YI YFB s=Some 4).
{ unfold YFB;rewrite Ybb;cbn[work_layer];unfold Qa4.Yao;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import QmG QeX Qwb.
Lemma YexF {F}(s t:state 64 F)arg w k:
code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->
source_work YI(Call(Some(None,None))(strlit "state_restore")[arg])s=Some k ->
k=YI(Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(YCu _ _ _ _ _ E W)as(vs&p&ls&sh&rv&z&j&Args&L&Run&J&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3e,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
erewrite(YexE _ w)in J;[now injection J as<-|reflexivity|exact Size].
Qed.

Lemma YexG {F}(s t:state 64 F)w rv k:
code s=Yi ->eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_frame_epilogue)s=Some k ->k<=22.
Proof.
intros C A Size E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaS p _ _ _ _ _(fun a b v H=>Yio p eq_refl a b _ H)E W)
as(mid&g&h&Choose&G&End&H& ->)end.
rewrite Ybb in H;injection H as<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite Ybb in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
-
destruct(YaN YI(Call(Some(None,None))(strlit "state_restore")[Yba(strlit "cur_cont")24])s)as(j&J).
pose proof J as J';rewrite Ybb in J';cbn[work_layer]in J';unfold Yba,Yfn in J';rewrite J' in G;injection G as<-.
assert(P:j=12)by exact(YexF s mid(Yba(strlit "cur_cont")24)w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as<-;change(11<=22);lia.
Qed.

Import QaX Qc4 QaJ QfU Qbf Qb4 Qbe QbL Qa0.
Lemma YexH {F} (s t:state 64 F)w k:
code s=Yi ->Ya s(strlit "done")(n2w 1) ->
eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(Ybv,s)=(None,t) ->source_work YI Ybv s=Some k ->
k<=51/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapC _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YahQ _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite Ybb in A;injection A as<-.
destruct(YahQ _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
pose proof(YdEB _ _ w C Snap Size Epi)as Data.
destruct(YCu _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(YexG(set_locals ls(dec_clock s))fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl start) (Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Yba(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(YapC _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YZa YI 0 Ypc 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+g)+(7+h))))in K;lia.
- destruct(Ya4 _ _ _ _ Finish)as(x&_&More);destruct(Ya4 _ _ _ _ More)as(y&_&Put).
destruct(YcX _ _ _ _ Put)as(v& [= <-] & ->);apply YaS.
Qed.


Lemma YexI {F} (s t:state 64 F)w k:
code s=Yi ->eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbS s t k ->4+k<=86.
Proof.
intros C Snap Size Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Same;exact C).
assert(Sm:eval mid(Yba(strlit "cur_cont")24)=Some(ValWord w))by
(change(eval(Yl mid) (Yba(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert(Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w))by
(change(FLOOKUP(globals(Yl mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert(Rm:eval mid(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(YexH mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.

Import Qrb Qh0.
Theorem YexJ {F}(s t:state 64 F)k:
code s=Yi ->YdED s ->YbS s t k ->4+k<=86.
Proof.
intros C[K Cases]Step.
assert(R:eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold YkW in K;cbn[eval]in K.
destruct(eval s(Yba(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as[Clean|(w&A&B)].
- pose proof(YapE s t k C Clean R Step);lia.
- exact(YexI s t w k C A B R Step).
Qed.
End Qb5p.

Module Qb5q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q5Z Qb5Q Qb5o Qye Qb5n Qc4 Qdh QaD Qb5p.
Definition YzJ {F}(s:state 64 F):=
(YaxF s \/YexA s) /\YdED s.
Theorem YexK {F}(s t:state 64 F)k:
mapped s ->YdED s ->
(forall u j,evaluate(YV,dec_clock s)=(None,u) ->source_work YI YV(dec_clock s)=Some j ->YbS(dec_clock s)u j) ->frame_trace s t k ->
k<=90/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\
evaluate(Ypc,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Kind&Quiet)AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in*.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(YexJ step u j(proj1 M)(conj Kind Quiet)Cleanup)as Price.
destruct Cleanup as(mid&last&h&Select&Done&Frame&Finish&_&Last&_).
change(Yl mid=Yl s)in Frame.
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qd1.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ intros ep Epi;destruct Quiet as[Clean|(w&Snap&Count)].
- apply(YdDw mid ep Cm);[change(eval(Yl mid)(Yba(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(YdEB mid ep w Cm);[change(eval(Yl mid)(Yba(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|
rewrite(f_equal(@globals _ _)Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid YkW=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x YkW)Frame)Kind)).
destruct(Yew8 mid last Done Same Km Finish)as(ep&Ep&Root).
assert(Off:Ya u(strlit "go")(n2w 0)).
{ destruct(YdU _ _ _ _ _ _ Iter)as(v&after& [= <-] &Body& ->).
destruct(Ya4 _ _ _ _ Body)as(first&Take&Next).
change(evaluate(YfU,Ya5 step)=(None,first))in Take;rewrite Select in Take;injection Take as<-.
change(evaluate(Ybv,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as<-.
apply YcJ;[discriminate|exact(YbMM ep last Root)]. }
destruct(YexD _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem YexL {F}(s t:state 64 F)k:
mapped s ->YzJ s ->frame_trace s t k ->
k<=90/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\
evaluate(Ypc,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Needs&Unmodified);apply YexK;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in*.
destruct Needs as[[H|H]|Ex];[exact(YaxE step u j H Iter J)| |exact(YexC step u j Ex Iter J)].
destruct(YaoP step u j H Iter J)as(mid&z&h&S&D&Eq&R&W&Last&Cost);exists mid,z,h;auto 10.
Qed.
Theorem YexM {F}(s t:state 64 F)rv k:
mapped s ->YzJ s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
k<=95/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\
evaluate(Ypc,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M Ready Run Work;destruct(YahX s t rv k Run Work)as(fin&j&Trace&End& ->).
destruct(YexL(set_var(strlit "go")(ValWord(n2w 1))s)fin j M Ready Trace)as(Bound& [Same|(ep&last&Eq&Root&Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.

Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YexN(s t:state 64 F)rv:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YzJ s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(YaN YI driver s)as(k&Work).
destruct(proj2(YexM s t rv k M Ready Run Work))as[Same|(ep&fin&E&Root&Back)].
- split;[exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
destruct(Yesu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep fin Me Owned Room Root(Yf9 s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G&W).
split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qb5q.

Module Qb5r.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam Qb5m QaX Qc4 QaJ Qb4 Qdh.
Definition YexO(op:word 64):=option_map(fun j=>44+j+95) (Yex7 op).
Theorem YexP {F}(s t:state 64 F)k:
code s=Yi ->eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->~YbS s t k ->
(forall pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->
exists price,Yex7(w2w b)=Some price) ->
YRL t/\exists pc(b:word 8)cap,eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YexO(w2w b)=Some cap/\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(YaoQ s t k C Run W)as[Clean|(pc&b&z&j&Pc&Fetch&J&Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price&Price).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in*.
destruct Either as[(rv&E&_)|(ex&h&E&Stopped&Handler&Cost)].
- exact(False_rect _(proj1(Yex9 _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(Yex9 _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold YexO;now rewrite Price|lia]]]].
Qed.
Definition YexQ:=
List.map(fun b=>YexO(n2w(N.of_nat b))) (List.seq 0 256).


Definition YexR:=List.fold_right(fun(q:option N)n=>match q with Some k=>N.max k n|None=>n end)0.
Definition YexS:=Eval vm_compute in YexR YexQ.


Lemma YexT:YexR YexQ=YexS.
Proof. vm_compute;reflexivity. Qed.
Lemma YexU qs k:List.In(Some k)qs ->k<=YexR qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros[E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem YexV(b:word 8)cap:YexO(w2w b)=Some cap ->cap<=YexS.
Proof.
intros Price;rewrite<-YexT;apply YexU.
unfold YexQ;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb5r.

Module Qb5s.
Import Qa3.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam Qb5m Qb5r QaX Qc4 QaJ Qb4 Qdh QeZ Qf4.
Theorem YexW {F}(s t:state 64 F)k:
code s=Yi ->eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->~YbS s t k ->
(forall pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->
exists price,Yex7(w2w b)=Some price) ->
exists en last rv err,Yl en=Yl s/\Ya en(strlit "err")err/\
evaluate(Ymy,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C Empty Run W Op Byte.
destruct(YnJ s t k C Run W)as[Clean|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price&Price).
set(site:=Ybm(Ya5 s)pc)in*.
destruct(Yhj site u _ j C Fetch Call Grade)as(z&g&J& [(rv&E&_)|(ex&h&E&Handler&H&_)]).
- exact(False_rect _(proj1(Yex9 _(Ya0 site(w2w b))z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(Yex9 _(Ya0 site(w2w b))z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u ex Cz eq_refl Handler)as(err&ls&v&rv&Id&Arg&Body&Finish).
exists(set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qb5s.

Module Qb5t.
Import Qb5s Qa3.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbm Qsg Qgw Qat QaE Qc7 QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qu5 QaU Qac QRR Qak Qb3u Qam Qb5m Qb5r QaX Qc4 QaJ Qb4 Qdh QeZ Qf4 Qgy QbF QaF QBk Qrb Qh0 Qah QQ.
Theorem YexX {F}(s t:state 64 F)k:
code s=Yi ->eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->~YbS s t k ->
(forall pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->
exists price,Yex7(w2w b)=Some price) ->
exists en last rv err,Yl en=Yl s/\Ya en(strlit "err")err/\
evaluate(Ymy,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof. exact(YexW s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)Ymy)
[strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YexY {F}(s t:state 64 F)ev rec err rv w:
mapped s ->Ybh s ->YF s ev ->YH ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->YdED t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(YnI s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys&Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&H&_);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(Yba(strlit "cur_cont")i)=eval s(Yba(strlit "cur_cont")i)).
{ intros i B No;unfold Yba;cbn[eval];rewrite(Ydx s _ _ _ Cur),(Ydx t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(YcMQ ev rec rec i Gap Fit(or_introl eq_refl)B No))|];reflexivity. }
split;[unfold YkW;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qb5t.

Module Qb5u.
Import Qb5m Qf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q5Z Qb5Q Qb5o Qye Qb5n Qc4 Qdh QaD Qb5p Qb5q Qb5t Qb5r Qcg QeZ Qbw QaF.
Definition YexZ {F}(s:state 64 F):=forall pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->
exists price,Yex7(w2w b)=Some price.
Definition YAj {F}(s:state 64 F):=exists ev rec w,
YF s ev/\YH ev/\scratchStart<=w2n rec/\Ybh s/\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev/\
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\
eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) /\YexZ s.

Theorem Yexa {F}(s t:state 64 F)rv k(P:state 64 F->Prop):
mapped s ->YAj s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall x y,mapped x ->evaluate(Ypc,x)=(None,y) ->P x ->P y) ->
(forall en last err val,Yl en=Yl s ->Ya en(strlit "err")err ->
evaluate(Ymy,en)=(Some(panSem.Return val),last) ->P en ->P last) ->
P s ->k<=99+YexS/\P t.
Proof.
intros M(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Kind&Snap&Count&Empty&Byte)Run Work Frame Finish Handler Ps.
destruct(YahX s t rv k Run Work)as(fin&j&Trace&End& ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Final:forall(a b:state 64 F),mapped a ->P a ->
(Yl b=Yl a \/exists ep last,Yl ep=Yl a/\evaluate(Ypc,ep)=(None,last) /\Yl b=Yl last) ->P b).
{ intros a b Ma Pa[Same|(ep&last&E&Root&Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(Yl ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+YexS);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in*.
assert(Um:YdED head).
{ split;[unfold YkW;cbn[eval];change(eval head(Yba(strlit "cur_cont")16))with(eval s(Yba(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(YbS step u j))as[Cleanup|Non].
+assert(All:forall z n,evaluate(YV,dec_clock head)=(None,z) ->source_work YI YV(dec_clock head)=Some n ->YbS(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as<-;injection W as<-;exact Cleanup. }
destruct(YexK head fin _ M Um All(frames_stepped head u fin j rest On Iter J Tail))as(B&Ef).
split;[lia|exact(Frame fin t End(Final head fin M(Frame s head eq_refl Ps)Ef))].
+destruct(YexP step u j(proj1 M)Empty Iter J Non Byte)as(Stop&pc&b&cap&Pc&Fetch&Price&Cost).
destruct(YexX step u j(proj1 M)Empty Iter J Non Byte)as(en&last&val&err&Begin&Arg&Body&Last).
change(Yl en=Yl s)in Begin.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(YQ _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Last;exact Ml).
assert(After:YdED last).
{ apply(YexY en last ev rec err val w Me);try assumption;
match goal with|- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(Yl en));rewrite Begin;assumption end end. }
assert(Settled:YzJ u)by(split;[left;right;exact Stop|change(YdED(Yl u));rewrite Last;exact After]).
destruct(YexL u fin rest Mu Settled Tail)as(Bound&Ef).
pose proof(YexV b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qb5u.

Module Qb5v.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import Qb5Y Qb5T QaA Qar Qh5 Qb5V QDR Qah.
Import Ast.
Import QN QT Qf4.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb5u Qb5q QmT Qpk QaF QaL QdB Qb5r QbF.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YSK bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End Qb5v.

Module Qb5w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qf4 Qb5Y QbF Qat QaE Qaj QCM QrN Qcc Qb5 Qai Qaa.

Import Qba QaF Qb4A.
Import Qd1 Qwb QIe Qb4 Qh0 QLZ QhB Qpk QoR Qak QmT Qa0 QaX QU QY Qaut QcW Qbp QaA Qar QbR QacS Qtc Qad Qa3 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb5Q Qb5V Qb5T Qb4V Qab Qcu Qse Qoy QdB QDR QeG Qah QIe Qwb Qak Qb4 QaJ QaX QaL.



Local Example dispatch_keeps_storage_name:
keeps_key(Yag true)Yhh YA=true.
Proof. vm_compute;reflexivity. Qed.

Import Qb5i Qcu Qpk Qbz QY.

 
Definition Yexb {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(Yaa(memory s)tx 40).

 




 




Import Parameters.
Import Qb5v Qb5u Qb5q Qoy.
 
End Qb5w.

Module Qb5x.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QcN.
Lemma Yexc {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yd6 s(Yaa(memory s)msg 152) ->
Yd6 s(Yaa(memory s)msg 160) ->
exists other,YdCH s hp msg other.
Proof.
intros(h&old&fresh&warm&H&Al&Hi&Bs&Tx&Fence&Msg&Bound&BG&TG&Bl&Tr&W&G&ND&Owned)Heap EA EB.
unfold Yo in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
unfold Yaa in EA,EB;unfold Yj in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qb5x.

Module QmF.
Import QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8 QaiD QahE QaiE Qdw QiB Qb5x Qaco QaI QcN Qbz QaiF.
Definition Ybz {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(Yaa(memory s)msg 152) /\w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160).
Lemma Yexd input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe wrapper ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->
Ybz wrapper msg.
Proof.
intros D start W U P Time Name;destruct(YczO input ctxt s0 k wrapper msg lower D W U P Time Name)
as(a&b&hp& (_&A) & (_&B) &_&Low&Order&_).
unfold Ybz,Yaa;unfold Yj in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma Yrj {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->(forall addr,YB msg 176 addr ->memory t addr=memory s addr) ->
Ybz s msg ->Ybz t msg.
Proof.
intros Fit Keep;unfold Ybz,Yaa;rewrite !Keep by(unfold YB;rewrite Yq by lia;lia);trivial.
Qed.
End QmF.

Module QpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YkF bo arr pl rows n bs(fun c=>c=ws)).
Definition Yf3(s:state 64 F):=mapped s/\ inv s/\ Yj s bo 24=Yj first bo 24/\ YoV s bs bo arr.
Local Abbreviation guard:=Yf3.
Lemma Yexe u v:Yl v=Yl u ->guard u ->guard v.
Proof.
intros E(Mu&Iu&Word&Rows);split.
- change(mapped(Yl v));rewrite E;exact Mu.
- split;[exact(YeaQ bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(Yj(Yl v)bo 24=Yj first bo 24)|change(YoV(Yl v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem Yexf en:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached QG.entry_call start Yal en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(YehA start lower guard Yexe _ Body en M At Cut Seed).
intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YekV start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YQ _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YeaO start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YeCQ start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Loop.
End QpR.

Module Qb5y.
Import Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qb1 Qbs Qcl Qbt Qas QaI QaW Qbb Qbd Qad Qfi Qa5 Qaq Qdc Qgj Qc6 Qf3 Qcr QT QU QJ Qoh QQ QY QaQ Qaj Qab Qa7 Qak Qae QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qca QeR Qes Qf3 QaC QFL Qar Qbs Qbb Qas Qaz QaI Qfj QhZ Qaq Qb2 Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yexg(bs bo:word 64)(b:word 64)(n:N):Prop:=
b=YE bs/\n=w2n bo-w2n(YE bs).










 



 



 



 
End Qb5y.

Module QIW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qb1L QCA QaM QZ Qv9 Qd0.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb1K Qb1d QFz QIU QmY Qd6 Qfx Qfe Qlz Qbb Qcj QgE Qas QaQ QbA Qd2 Qbd Qae.
Theorem Yexh {F}(s:state 64 F)bs bo arr:
sourceBase<=w2n bs ->Yr1 s bs ->w2n(YE bs)<=w2n bo ->YoV s bs bo arr.
Proof.
intros Low(Room&Key&Order)Before hp items Bind Ready.
destruct(YcnB s bs(YE bs)(block_rows++[YaF])(Yab bs(n2w 80))
ltac:(lia)Ycn9 Order)as(initial&Fields&Ordered).
assert(Eq:items=initial).
{ apply(YuE s hp(YE bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(Y9Z s _ _ _ item Ordered I)as(stop&_&Max&R);exact(Ycn1 s stop _ item R Max). }
subst items;apply(YejV _ _ _ _ _ _ Ordered);now left.
Qed.

Theorem Y8Y input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->
Yl first=Yl b ->YbP first bo arr pl rows n bs ws ->
sourceBase<=w2n bs/\Yr1 first bs/\w2n(YE bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(YczA input ctxt s0 k sys lower D Sys Cut U P)
as(b0&f0&header&out&a0&p0&rs&n0&owner&B0&_&Fm&_&J0&W&KeyEnd&Order&Initial&_).
assert(b0=b)by(exact(YfG start b0 b(evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs&_&_&Rlo&Rend&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
destruct W as(_&Owner&_).
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as<-.
destruct J0 as(h0&key0&l0&head&tab0&_&_&_&_&_&_&_&_& (Name&_) &_).
change(FLOOKUP(globals(Yl f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(Yl first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as<-.
split;[lia|split;[|lia]].
change(Yr1(Yl first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.

Theorem Yexi input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->
Yl first=Yl b ->YbP first bo arr pl rows n bs ws ->
YoV first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(Y8Y input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low&Initial&Bound);exact(Yexh first bs bo arr Low Initial Bound).
Qed.
End QIW.

Module QxN.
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
Import QN QT QJ QQ QG Qab Qa7 Qaa Qdi Qpp QqU Qbi Qb0 QaY QaN Qag Qea QcD.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yexj:=spine_route YlG YkH.
Example systems_loop_route:unique_route Yexj YlG YkH(Seq Yek Yfp).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YMP {F}(start initial:state 64 F):
mapped start ->reached QG.entry_call start(Seq Yek Yfp)initial ->
exists first,reached QG.entry_call start YkH first/\
follows_route Yexj YkH first(Seq Yek Yfp)initial.
Proof. intros M At;exact(YeF _ _ _ _ start initial systems_loop_route(proj1 M)At). Qed.
Import Qea QcD.
Definition Yexk:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition Yexl:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition Yexm(p:prog 64):=match p with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition Yexn(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[]=>bool_decide(f=strlit "state_fresh_tx")
|panLang.Call(Some(None,None))f[Const n]=>bool_decide(f=strlit "track_ancestor_access") &&bool_decide(n=n2w 1)
|panLang.Call(Some(None,None))f[_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction")
|_=>false end.
Lemma Yexo p:Yexn p=true ->p=Yexk \/p=Yexl \/Yexm p=true.
Proof.
destruct p;try discriminate;unfold Yexn;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate;
intros Check;repeat match type of Check with _&&_=true=>apply andb_true_iff in Check as[Check Num]end;
try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if YlG p then true else match p with
|Dec _ _ _ q=>loop_prefix_check q
|Seq a b=>(Ylx no_reads a||Yexn a) &&loop_prefix_check b
|_=>false end.
Example system_effects_checked:
spine_check Yexj YlG YlG YkH=true/\loop_prefix_check YkH=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yexp {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yy a=Yy b ->P a ->P b) ->
(forall a u v,Yexn a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YlG target fin p s ->loop_prefix_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[symmetry;exact(Yf5 _(@Yg5 F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End QxN.

Module Qvb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcc Qre QVr QeQ Qwt Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS QuB Qem Qdf QqK Qac QPl Qbo Qay Qdb Qbl Qdq Qev Qdw Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qlz Qre QoG QgE Qbd QbA Qbb Qcj Qas Qbt Qdc Qnl Qic Qaq QaO.
Lemma Yexq {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbP s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->Y6H s t hp bs ->
Yui s bs property ->Yui t bs property.
Proof.
intros((_&PlLo&PlEnd&_) &_&Ix&_)H Dom Byte Keep Sep.
destruct Ix as(h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(YaR t bs)(block_rows++[YaF])items).
{ eapply(ProofBatch0069.Qre.YeC9 s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:YdP t hp(YC2 bs pl rows n log bo arr buf)items).
{ apply(Yw6 s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros q b len a In S(Lo&Hi).
pose proof(Yda s hp q b len(proj1(proj1 Group q In))S)as(Lower&End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len(or_introl(conj eq_refl eq_refl))S)as Apart.
unfold YU in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(YuE t top hp bs _ xs items Slots BindT Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.




Theorem Yexr {F}(s t:state 64 F)bo arr pl rows n bs cell property:
mapped s ->evaluate(YsW,s)=(None,t) ->
YbP s bo arr pl rows n bs cell ->Yui s bs property ->Yui t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&
Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s/\memory last a=memory s a)
by(intros a Safe;exact(YWW en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(Yexq s(set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem Yexs {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(YsW,s)=(None,t) ->
YbP s bo arr pl rows n bs cell ->YoV s bs bo arr ->YoV t bs bo arr.
Proof. exact(Yexr s t bo arr pl rows n bs cell(YejT bo arr)). Qed.
End Qvb.

Module QIb.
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
Import QN QT QJ QQ QG Qab Qa7 Qaa Qdi Qpp QqU Qbi Qb0 QaY QaN Qag Qea QcD.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QxN QKd QaM Qam Qlr Qdw.
Local Abbreviation loop_entry:=(Seq Yek Yfp).
Local Example distinct_systems_to_loop:route_distinct Yexj YkH=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yext {F}(start u v:state 64 F):
mapped start ->reached QG.entry_call start loop_entry u ->
reached QG.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(YMP start u M A)as(b&R&P).
destruct(YMP start v M B)as(c&S&Q).
assert(E:b=c)by(exact(YfG start b c(proj1 M)R S));subst c.
exact(Yef4 _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M R))distinct_systems_to_loop P Q).
Qed.

Theorem Y8x {F}(start en init:state 64 F)lower:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
reached QG.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(YJu start en M At)as(i&head&j&ls&rv&ret&I&P&_).
rewrite<-(Yext start i init M I R).
exact(N.le_trans _ _ _ T(YaE _ _ _ _ P)).
Qed.
End QIb.

Module QSE.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QG QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK Qxr.
Open Scope N_scope.

Definition YjN {F}(s:state 64 F)bs bo:=
Yui s bs(fun items=>forall row,List.In row items ->Yav(Yexg bs bo)row).

Theorem Yexu {F}(start s t:state 64 F)lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ynk s ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
YbP s bo arr pl rows n bs ws ->YjN s bs bo ->YjN t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YeCM start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)
as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(proj2(YekR s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.

Theorem Yexv {F}(start first en:state 64 F)lower bo arr pl rows n bs ws:
let guard:=Yf3 first bo arr pl rows n bs ws in
let combined:=fun u=>guard u/\YjN u bs bo in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->combined init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached QG.entry_call start Yal en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(YehA start lower combined _ _ Body en M At Cut Init).
- intros u v E[G Gap];split;[exact(Yexe _ _ _ _ _ _ _ _ u v E G)|].
change(YjN(Yl v)bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T[(Mu& [Out Cat] &Word&Receipt)Gap].
destruct(YekV start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Receipt)as(E&End).
split;[|exact(Yexu start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Gap)].
split;[exact(YQ _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeaO start u v lower rv bo arr(n2w 0)M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Site Run Out).
+intros c C;exact(YeCQ start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.

Import QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V Qv9 QN QT.
Lemma Yexw {F}(s:state 64 F)bs bo:
sourceBase<=w2n bs ->Yr1 s bs ->YjN s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(Yexh s bs(YE bs)bo Low Init(N.le_refl _)hp items Bind Ready row In x k Seg)as Apart.
unfold YU,Yc6 in*;lia.
Qed.




Import QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.




Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End QSE.

Module Qb5z.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yexx(p:prog 64):=match p with DecCall _ _ f _(Seq Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "decode_transaction") &&bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry YhT Yexx Yu5)(functions guestAst)=true/\
Ye7 YhT Yexx Yu5 QG.entry_call=true/\
Ye7 YhT Yexx Yu5 Ydv=false/\
forallb(YaG Yexx QcG.writer_family)(functions guestAst)=true/\
excludes_site Yexx QcG.writer_family Ytp=true/\
forallb(YaG Yexx YN9)(functions guestAst)=true/\excludes_site Yexx YN9 YpW=true/\
Yexx Yas=false/\Yexx(Seq YpW Yr4)=false/\Yexx Ydv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yexy {F}(start s:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Ydv s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists hp fp sp,YaL s hp fp sp/\YbI hp fp sp/\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(YdK7 Yexx Ydv start s lower decoder_after_block_record M B Prior Saved At Time)
as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:Y8 s).
{ eapply(YkR Yexx start s Ydv lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End Qb5z.

Module Qb60.
Import QU.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah Qbi QLK QYb QaY QbE QmP QahG.
Definition Yexz {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached QG.entry_call start(Seq Yek Yfp)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->Yao tx_guard head=true ->
evaluate(Ydv,dec_clock head)=(None,finish) ->reached Ydv(dec_clock head)Yal en ->
Ya en(strlit "index")(n2w(N.of_nat j)) ->evaluate(Yal,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem Yey0 {F}(start initial head:state 64 F)j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->Yexz start lower bo off limit ->
reached QG.entry_call start(Seq Yek Yfp)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached QG.entry_call start Yek initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Loop(Ycqk _ _ _ Past))as Visit.
destruct(YbqS _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia)ltac:(lia))as(Bp&Old).
pose proof(Ycqi _ _ _ Past(Ycqh _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(YdZW(dec_clock prior)finish(N.of_nat j) (proj1 Mi)Ix Run)
as(d&dz&en&z&val&rv&DecodeAt&Decode&Min&Reach&Index&Men&Body&Out&_&Gin).
destruct(Yexy start(dec_clock prior)lower bo M B U P Iter ltac:(lia)Bp)
as(hp&fp&sp&Ptr&Ord&Room).
assert(Pd:YaL d hp fp sp)by(unfold YaL;rewrite Gin;exact Ptr).
destruct(Ycrf d dz hp fp sp val(bo+n2w off)%w(path_mapped _ _ _ _ Mi DecodeAt)Pd Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)
as(_&_&_&_&Input).
pose proof(YaO _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")Ynq Ydv=true)Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia)Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")Ynq Ydv=true)_ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem Yey1 {F}(start en:state 64 F)lower bo off i:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->Yexz start lower bo off i ->
reached QG.entry_call start Yal en ->Ya en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached QG.entry_call start(Seq Yek Yfp)initial/\
reached(Seq Yek Yfp)initial Yal en/\
(FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->
memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(Ycqa start en M Site)as(u&Dispatch&CallEdge&G&Mem&Dom&Index).
destruct(YcqU start u M Dispatch)as(iter&ls&rv&last&At&Inner&Call&Decode&G2&Mem2&Dom2&Iv).
destruct(Yki _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcqS start head M Loop)as(initial&j&Init&Past).
assert(Branch:reached Ydv(dec_clock head)Yal en)by(eapply reached_child;eassumption).
pose proof(YaE _ _ _ _ Branch)as Time.
assert(Visit:reached QG.entry_call start Yek initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply Yn;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Ycqk _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(Ycqi _ _ _ Past(Ycqh _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:Ya en(strlit "index")(n2w(N.of_nat j)))by(unfold Ya;rewrite Index,Iv;exact Ordinal);unfold Ya in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(Ycqj _ _ _ Past(proj2(path_mapped _ _ _ _ M Init)))as(_&Rank).
pose proof(Yahk initial)as R;assert(Yahj<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(Yey0 start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh&Eh).
destruct(Yexy start(dec_clock head)lower bo M B U P At ltac:(lia)Bh)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ycrf(set_locals ls(dec_clock(dec_clock head)))last hp fp sp rv(bo+n2w off)%w Mi Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End Qb60.

Module QFP.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5z Qtf Qagh.
Import SourceSemantics.


Import QU.

Import Qpp QZm QaM Qbi QLK QYb QaY QbE QmP QahG QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam QG Qb5z Qtf Qagh Qa4 Qa9 Qah QZQ QaYc QnV Qaa QaV QrW Qca Qb60.

Example environment_name_checked:forallb(Qah.entry_ok(strlit "be")Ynq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yey2 input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yal en ->lower<=clock en ->
exists iter,reached QG.entry_call start Ydv iter/\reached Ydv iter Yal en/\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\
forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(Ycqa start en M At)as(u&U&Edge&Ge&Me&_&_).
destruct(YcqU start u M U)as(iter&ls&rv&last&Iter&IU&Entry&Dec&Gu&Mu&_&_).
pose proof(Yn _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as IE.
pose proof(YaE _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")Ynq Ydv=true)IE)).
- intros bo target Bo Small.
destruct(Yexy start iter lower bo M B Prior Saved Iter ltac:(lia)Bo)as(hp&fp&sp&Ptr&Ord&Room).
destruct Entry as(vs&Args&Look&Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(Ycrf _ last hp fp sp rv target Md Ptr Ord ltac:(lia)Dec)as(_&_&_&_&Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.

 
Definition Yey3 {F}(start:state 64 F)lower:=forall en z rv be,
reached QG.entry_call start Yal en ->evaluate(Yal,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

 
Theorem Yey4 input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Ydv s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->
evaluate(Ydv,s)=(None,t) ->source_work YI Ydv s=Some work ->
exists entry z rv,reached Ydv s Yal entry/\ evaluate(Yal,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target/\Yy t=Yy z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(Yexy start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yahe s t work(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaL d hp fp sp)by(unfold YaL;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(Ycrf d dz hp fp sp tx target Md Pd Ord ltac:(lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.

Lemma Yey5 input ctxt s0 k initial head j lower bo be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->Yey3 start lower ->
reached QG.entry_call start Yek initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\
memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(Yn _ _ _ _ _ _ Loop(Ycqk _ _ _ Past))as Visit.
destruct(YbqS _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp&Ep&Old).
destruct(YaN YI Ydv(dec_clock prior))as(w&Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(Yey4 input ctxt s0 k(dec_clock prior)finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia)Bi Small Run Price)as(en&z&rv&Reach&Body&Input&Out).
pose proof(YaO _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")Ynq Ydv=true)Reach));exact Ep. }
pose proof(Frame _ _ _ _(Yn _ _ _ _ _ _ Iter Reach)Body ltac:(lia)Ee)as Keep.
split;[|split].
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")Ynq Ydv=true)_ _ Run);exact Bp.
- rewrite(Yap _ _ environment_name_checked(_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")Ynq Ydv=true)_ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.

 
Theorem Yey6 input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->Yey3 start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists initial,reached QG.entry_call start(Seq Yek Yfp)initial/\
reached(Seq Yek Yfp)initial Yal en/\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\
forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(Yey2 input ctxt s0 k en lower D M B U P Site Cut)as(iter&At&Inner&Be&Words).
destruct(Yki _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcqS start head M Loop)as(initial&j&Init&Past).
pose proof(YaE _ _ _ _ Inner)as Time.
assert(Visit:reached QG.entry_call start Yek initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached(Seq Yek Yfp)initial Yek head).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Ycqk _ _ _ Past)]. }
assert(Whole:reached(Seq Yek Yfp)initial Yal en).
{ eapply Yn;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")Ynq(Seq Yek Yfp)=true)Whole)).
- intros bo be Bs Ee Small.
destruct(Yey5 input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh&_&Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End QFP.

Module QPo.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import QVs Qwn QoG QFP Qah Qgx.
Lemma Yey7 {F}(s t:state 64 F)bs prop:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
Yui s bs prop ->Yui t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom&Read) &Fields);split;[split|exact Fields].
+now rewrite<-D.
+unfold Yj in*;now rewrite<-Mem.
- intros r I;destruct(Ready r I)as(L&W&S&C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(YfF t s hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl
(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.

Lemma Yey8 {F}(s t:state 64 F)bs bo arr:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
YoV s bs bo arr ->YoV t bs bo arr.
Proof.
intros D B Mem R;exact(Yey7 s t bs _ D B Mem R).
Qed.
End QPo.

Module QsX.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz QgE Qb5y Qas Qa5 Qio QzS QbO QoG Qco QJ Qeu Qag QcD QPo QfF QdT Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yey9 {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
YoV s bs(YE bs)arr ->YjN s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Yc6 in*;lia.
Qed.

Lemma YeyA {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
YoV s bs(YE bs)arr ->YoV s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Yc6 in*;lia.
Qed.

Lemma YeyB {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
YjN s bs bo ->YoV s bs bo arr ->YoV s bs(YE bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_&_&St&_).
unfold YZ,YJQ,YtE in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Yc6 in*;lia.
Qed.

 
Theorem YeyC {F}(s t:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
(YoV s bs(YE bs)arr ->YoV t bs(YE bs)arr) ->
YjN s bs bo ->YoV s bs bo arr ->
YjN t bs bo/\YoV t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(YeyB s bs bo arr Lo Hi E R))as T.
exact(conj(Yey9 t bs bo arr Lo Hi T)(YeyA t bs bo arr Lo Hi T)).
Qed.

 
Lemma YpE {F}(u v:state 64 F)bs property:
Yl v=Yl u ->Yui u bs property ->Yui v bs property.
Proof. intros E R;change(Yui(Yl v)bs property);rewrite E;exact R. Qed.

 



 
Definition Ye0 {F}(s:state 64 F)bs arr:=YoV s bs(YE bs)arr.




 



Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.




Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].



 






 



 
End QsX.

Module Qb61.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YeyD spec:List.In spec(block_rows++[YaF]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.

 
Lemma YeyE {F}(s t:state 64 F)bs specs xs items:
(forall spec,List.In spec specs ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
List.Forall2(YaR t bs)specs xs ->List.Forall2(YaR s bs)specs items ->
forall q,List.In q xs ->exists i,List.In i items/\Yx i=Yx q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_&Gx) &_);destruct Ri as((_&Gi) &_).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j&Ij&E);exists j;split;[right;exact Ij|exact E].
Qed.

 






 



 
End Qb61.

Module Qb62.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YeyF {F}(s:state 64 F)hp owns(G:word 64->N->Prop)rows:
YcY s hp(fun b n=>owns b n \/G b n)rows<->YcY s hp owns rows/\(forall r,List.In r rows ->Yav G r).
Proof.
split.
- intros(Items&Pairs);split;[split;[|exact Pairs]|].
+intros r In;destruct(Items r In)as(Ready&A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+intros r In b n c k Gb S;exact(proj2(Items r In)b n c k(or_intror Gb)S).
- intros((Items&Pairs) &Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready&A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.

 
Theorem YeyG {F}(s t:state 64 F)hp owns(G:word 64->N->Prop)r rows key value ret:
YaB s hp r ->YcY s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->Yav G q) ->
(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycy key(Yau r)cell ->exists b n,YmT owns rows b n/\YB b n cell) ->
w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdA r new=r \/w2n hp<=w2n(array_keys new)) /\YaB t stop(YdA r new) /\
YcY t stop owns(YdA r new::rows) /\(forall q,List.In q(YdA r new::rows) ->Yav G q) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':YcY s hp owns'(r::rows))by exact(proj2(YeyF s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,Ycy key(Yau r)cell ->exists b n,YmT owns' rows b n/\YB b n cell).
{ intros cell Q;destruct(Query cell Q)as(b&n&Os&C);exists b,n;split;[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(YeI4 s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)
as(stop&new&Ht&At&Range&Origin&Rd&Grp2&Frame).
destruct(proj1(YeyF t stop owns G _)Grp2)as(G1&G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem YeyH {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop)dst rows src rv:
mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)start ->
Ya start(strlit "src")(Yx src) ->Ya start(strlit "dst")(Yx dst) ->
List.In src rows ->Yau src=Yau dst ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB start hp dst ->
YcY start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->Yav G q) ->
evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
exists h a,Yo t h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\
(YdA dst a=dst \/w2n hp<=w2n(array_keys a)) /\YaB t h(YdA dst a) /\
YcY t h owns(YdA dst a::rows) /\(forall q,List.In q(YdA dst a::rows) ->Yav G q) /\
forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(YeI9 initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready
(proj2(YeyF start hp owns G _)(conj Grp Gap))Run)
as(h&a&Ht&At&Range&Origin&Rd&Grp2&Frame).
destruct(proj1(YeyF t h owns G _)Grp2)as(G1&G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q&In&S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem YeyI {F}(s0 t:state 64 F)stop owns bs arr items members:
let G:=fun(b:word 64)(n:N)=>b=YE bs/\n=Yc6(YE bs)arr in
(forall spec,List.In spec(block_rows++[YaF]) ->Yj t bs(record_offset spec)=Yj s0 bs(record_offset spec)) ->
List.Forall2(YaR s0 bs)(block_rows++[YaF])items ->
(forall i,List.In i items ->exists m,List.In m members/\Yx m=Yx i) ->
YcY t stop owns members ->(forall q,List.In q members ->Yav G q) ->
Ye0 t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(YeyE s0 t bs _ xs items Same BindT Bind0 q Inq)as(i&Ii&Ai).
destruct(Cover i Ii)as(m&Im&Am).
assert(Eq:q=m).
{ apply(Ya7 t hp' stop q m(YaQ t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.

Import Qbg QPo QsX.



 



 
End Qb62.

Module Qvw.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Definition YB2(bs arr:word 64)(b:word 64)(n:N):Prop:=b=YE bs/\ n=Yc6(YE bs)arr.
Definition YeyJ f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qah.entry_ok(strlit "ts")YeyJ)(functions guestAst)=true/\
keeps_key(strlit "ts")YeyJ union_body=true/\keeps_key(strlit "bs")Ydj union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YCe spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.

 
Definition Yhz {F}(s:state 64 F)hp owns bs ts arr old others:=
Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
(forall spec,List.In spec tx_rows ->exists q,List.In q others/\YaR s ts spec q) /\
(forall r,List.In r old ->YaB s hp r) /\
YcY s hp owns(old++others) /\List.NoDup(map Yx(old++others)) /\
(forall q,List.In q(old++others) ->Yav(YB2 bs arr)q) /\
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128/\w2n arr+128<=w2n hp/\
owns bs 80/\owns ts 72.

Definition YeyK(x y:table_instance):=Qas.Yx x=Qas.Yx y/\Yau x=Yau y/\Qas.table_stride x=Qas.table_stride y.
Lemma YeyL {F}(s t:state 64 F)base specs xs ys:
(forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w/\
Yj t base(record_offset spec)=Yj s base(record_offset spec)) ->
List.Forall2(YaR s base)specs xs ->List.Forall2 YeyK xs ys ->List.Forall2(YaR t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D&G);destruct Rx as((Dx&Gx) &Bx&Sx);destruct Sh as(A&B&C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite<-B;exact Bx|rewrite<-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma YeyM l:List.Forall2 YeyK l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.

Theorem YeyN {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(YAc off)s ->
List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
Yhz s hp owns bs ts arr old others ->evaluate(YAc off,s)=(None,t) ->
exists h old',w2n hp<=w2n h/\Yhz t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ybl s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(YcPY s t off bs ts(Yx src)(Yx dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en&fin&ret&Edge&Dst&Src&Fen&Eu&Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcY en hp owns(dst::rows)).
{ apply(YU9 s en hp owns _ Fen);exact(YeZ5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yav(YB2 bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
assert(GB:forall b n,YB2 bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc6;lia. }
destruct(YeyH initial en fin hp owns(YB2 bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YP _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yap _ _(proj1 union_keeps_records)(union_body,en)(YP _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++YdA dst a::post).
assert(InEq2:forall x,List.In x(YdA dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
exists h,old';split;[lia|].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YeyL s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YeyD spec I)].
- unfold old';apply List.Forall2_app;[apply YeyM|constructor;[repeat split|apply YeyM]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yj in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YCe spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(YaB(Yl t)h(YdA dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:YaB s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(YfF s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeZ5 t h owns _ _ InEq2);exact(YU9 fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Definition YeyO:=[seq_second;seq_second;seq_second;seq_second;seq_second].

Lemma YLa {F}(initial s u:state 64 F)off tail(r:prog 64):
reached QG.entry_call initial(Seq(YAc off)tail)s ->child_run(Seq(YAc off)tail)s r u ->
r=tail ->tail<>YAc off ->reached QG.entry_call initial(YAc off)s/\evaluate(YAc off,s)=(None,u).
Proof.
intros At E ->Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

 
Theorem YeyP {F}(initial x y:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YeyO(Yh guestFn_merge_tx_into_block)x YvK y ->
Yhz x hp owns bs ts arr old others ->
exists h old',w2n hp<=w2n h/\Yhz y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right YYP]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YLa initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeyN initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1&o1&L1&T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YLa initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeyN initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2&o2&L2&T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YLa initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeyN initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3&o3&L3&T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YLa initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeyN initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4&o4&L4&T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YLa initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeyN initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5&o5&L5&T5).
exists h5,o5;split;[lia|exact T5].
Qed.

Import Qeu Qyg QaB QaD QfF Qac QcK.
 
Definition YeyQ(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=YeyQ(YeyQ(YeyQ(YeyQ YvK))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition YeyR:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Example storage_shapes:
(exists k e q,YvK=Dec k One e q/\(exists k2 e2 q2,q=Dec k2 One e2 q2/\(exists k3 e3 q3,q2=Dec k3 One e3 q3/\
(exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\
storage_seq=Seq storage_loop YeyR/\storage_loop=While storage_guard storage_body/\
YeyR=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.

 
Theorem YeyS {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop)ret:
code start=Yi ->reached root start YvK y ->
YFp root start P storage_body ->P(Yl y) ->
evaluate(YvK,y)=(Some(panSem.Return ret),z) ->P(Yl z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1&e1&q1&S1&k2&e2&q2&S2&k3&e3&q3&S3&k4&e4&S4) &Sq&Sl&Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1&l1&_&_&R1&E1& ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2&l2&_&_&R2&E2& ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3&l3&_&_&R3&E3& ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4&l4&_&_&R4&E4& ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))
by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(YbkE root start P storage_guard storage_body Body)as LoopFrame;rewrite<-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(Yl u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _<-.
exact Pu.
Qed.

Import Quz QbC.
 
Definition YeyT(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qas.Yx q=v.
Definition YeyU {F} owns bs ts arr(s:state 64 F):=exists h old others,Yhz s h owns bs ts arr old others/\
(exists bouter,Yj s bs 32=panSem.Word bouter/\Ysv s bouter(YeyT others)) /\
(exists outer,Yj s ts 32=panSem.Word outer/\Ysv s outer(YeyT others)).

 
Definition YeyV {F} owns bs ts arr(s:state 64 F):=exists x,Yl x=Yl s/\YeyU owns bs ts arr x.

Lemma YeyW {F}(s:state 64 F)h owns bs ts arr old others:
Yhz s h owns bs ts arr old others ->Ye0 s bs arr.
Proof.
intros(_&_&_&_&_&Bind&_&_&Grp&_&Gap&_).
apply(YeyI s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.

 
Theorem merge_rows {F}(initial x y z:state 64 F)hp owns bs ts arr old others ret:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YeyO(Yh guestFn_merge_tx_into_block)x YvK y ->
Yhz x hp owns bs ts arr old others ->
(forall h old' others',Yhz y h owns bs ts arr old' others' ->
(exists bouter,Yj y bs 32=panSem.Word bouter/\Ysv y bouter(YeyT others')) /\
(exists outer,Yj y ts 32=panSem.Word outer/\Ysv y outer(YeyT others'))) ->
YFp(Yh guestFn_merge_tx_into_block)x(YeyV owns bs ts arr)storage_body ->
evaluate(YvK,y)=(Some(panSem.Return ret),z) ->Ye0 z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(YeyP initial x y hp owns bs ts arr old others M At Route T0)as(h&old' &_&Ty).
assert(Iy:YeyV owns bs ts arr(Yl y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(YeyS _ x y z _ ret(YP _ _(proj1 M)_ _ At)(YdO _ _ _ _ _ Route)Iter Iy Run)as(w&Fw&h' &o&ot&Tw&_).
apply(YpE w z bs _(eq_sym Fw)).
exact(YeyW w h' owns bs ts arr o ot Tw).
Qed.
End Qvw.
