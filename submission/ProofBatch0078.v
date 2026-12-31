From Candidate Require Import ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0068 ProofBatch0067 ProofBatch0069 ProofBatch0070 ProofBatch0077 ProofBatch0045 ProofBatch0056 ProofBatch0057 ProofBatch0074 ProofBatch0073 ProofBatch0061 ProofBatch0063 ProofBatch0041 ProofBatch0072 ProofBatch0010 ProofBatch0005 ProofBatch0064 ProofBatch0004 ProofBatch0059 ProofBatch0008 ProofBatch0058 ProofBatch0009 ProofBatch0026 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0071 ProofBatch0019 ProofBatch0075 ProofBatch0076 ProofBatch0062 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qb4y.
Import Qat Qai.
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
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qck Qho QlI QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcR QcQ.
Import alignment.
Import QE0 Qb4r Qb4v.
  Theorem Yerp input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx log builder ->Yera en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yera last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4E en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(Yerh en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
- apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- exact(Yap _ _(proj1 witness_preserves_storage_index)(after_block_read,en)C(proj2 witness_preserves_storage_index)_ _ Run).
Qed.
End Qb4y.
Module Qb4z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QJ Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS QOS.
Import SourceSemantics.
Import QXN QXT QjH QcQ.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYb QXU QcQ QW9 Qeg QEx QUh QfA Qat QZs QCx QY0 QZt.
Import alignment.
Import QYS QZw QT0 QZx QWW Qay QlA Qdr QfN Qeo Qju Qab.
Import QeW Qb4v.
  Definition YWb {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcV s hp directory segments records zones/\ Ymj s hp bs pl rows n bo arr tx log builder segments records zones/\ Yera s bs pl rows n bo arr tx log builder buf segments records zones/\ YwS directory records zones floor/\floor<=w2n hp/\ YTm segments records zones bs tx buf cell.
Lemma Yerq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yl t=Yl s ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->YWb t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(YuO s t hp directory segments records zones Frame Dir).
- split.
+change(Ymj(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(Yerf s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qb4z.
Module Qb50.
Import Base Classical.
Import words.
Import panSem.
Import QeW QfN Qeo Qdr Qat Qae Qab QlA.
Open Scope N_scope.
Import Qb4v Qb4w Qb4z.
  Definition YoQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcV s hp directory segments records zones/\ Ymj s hp bs pl rows n bo arr tx log builder segments records zones/\ Yera s bs pl rows n bo arr tx log builder buf segments records zones/\ YwS directory records zones floor/\floor<=w2n hp/\ YTm segments records zones bs tx buf cell/\ Yerl s hp directory segments records zones ceiling.
Lemma Yerr {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YWb s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma Yers {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:YWb s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->w2n hp<=ceiling ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions(Yerm s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma Yert {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Yl t=Yl s ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YoQ t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuO s t hp directory segments records zones Same Dir).
- split.
+change(Ymj(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(Yerf s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Yerl(Yl t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qb50.
Module Qb51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qbh Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import Qat QcJ QbC Qck Qdr QBq QauX QeW Qeo Qcy Qay.
Import Qb4v Qb4w Qb4z Qb50.
  Theorem Yeru {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:let builder:=BuilderKeyBuffer buf in let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YoQ t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeB3 s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(YqQ s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(Yeri s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' & (h&dest&index&OldHp&NewHp&Name&Same&Old&New) & (h2&dest2&sindex&OldHp2&NewHp2&SName&SSame&SOld&SNew)).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
unfold Yn in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as<-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(Ye9F hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeD0 hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yern s t hp top directory parts more records zones ceiling index sindex Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New SName SSame SOld SNew).
Qed.
Theorem Yerv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YWb t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(Yers s h bs pl rows n bo arr tx log buf cell directory floor(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(Yeru s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(Yerr t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem Yerw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret:let builder:=BuilderKeyBuffer buf in let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YWb t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->Yd1 s h owns(os++fs) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yq q<>tab/\YV q b len) /\YA b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(Yerv s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End Qb51.
Module Qb52.
Import Qat.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QZ QgU QbX Qab Qau Qfq Qa0 Qa7.
Import alignment.
Import Qck Qa0.
Open Scope N_scope.
  Lemma Yerx {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:Ya2 s bs pl rows n bo arr tx log builder ->List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->Yj s tx w=Word a ->Yj s tx j=Word b ->a<>b.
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
destruct R1 as((_&G1) &_);destruct R2 as((_&G2) &_);destruct R3 as((_&G3) &_);destruct R4 as((_&G4) &_);destruct R5 as((_&G5) &_);destruct R6 as((_&G6) &_);destruct R7 as((_&G7) &_);destruct R8 as((_&G8) &_).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_=>apply List.NoDup_cons_iff in H as[? H]end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];match goal with Ha:Yj s tx ?w=Word a,Hb:Yj s tx ?j=Word a|- _=>repeat match goal with G:Yj s tx w=Word(Yq ?y) |- _=>rewrite G in Ha;injection Ha as Ha;clear G end;repeat match goal with G:Yj s tx j=Word(Yq ?y) |- _=>rewrite G in Hb;injection Hb as Hb;clear G end end;subst a;cbn[List.In]in*;intuition congruence.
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
Import Ast.
Import Parameters.
Import QDu Qck Qa0 Qbk QaT QbC Qat Qay Qab Qaz QQ QN QT QJ QZ Qau QbA QcJ QaK QU Qct Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH2 Qb4z Qb51.
  Import Qazd Qb52 Qar Qck.
  Definition journal_header {F}(s:state 64 F)(tx a:word 64):=exists j tab,List.In j[16;32;48;64;24;56] /\Yj s tx j=Word tab/\YA tab 88 a.
Definition Yery {F}(bs tx:word 64)(x y:state 64 F):=forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/YA tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma Yerz {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny&Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows/\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; [exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)]; (split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma Yes0 {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:Ya2 s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yj s bs 72=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ij Ga Gb Eq;subst b.
destruct(Ybo s bs _ old YaJ Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybo s tx tx_rows fresh r Tx Ir)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yj s bs 72=Word(Yq q))in Gq.
change(Yj s tx(record_offset r)=Word(Yq q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(Yerz _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yes1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9h block,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ YWb t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaJ else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaJ]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yao s base(record_offset row)(Yq r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybo s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybo s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YE4 kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDb s "bs" bs 72(Yq r)Bs Slot).
- exact(YDb s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YE3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(Yerq s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,owns b len/\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yyk bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YeZM en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Peer&Keep).
split;[exact Tables|split].
- apply(Yerq last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(Yerw en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j&tab&Ij&Gj&Cj).
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+exact(Yes0 s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+exact(Yerx s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity)Ij De Gj eq_refl).
Qed.
Theorem Yes2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9h block,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ YWb t bs pl rows n bo arr tx log buf cell directory floor/\ Yery bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(Yes1 s t bs pl rows n bo arr tx log buf cell directory floor block addr M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep&Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low&Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;unfold Ybz;right;right;right;right;right;split;reflexivity.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qb53.
Module Qb54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDu Qck Qa0 QaT QbC Qat Qab QN QT QJ QZ Qau QbA QcJ Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb53 Qa7 Qau Qae.
  Lemma Yes3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:Ya2 s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yj s tx j=Word tab ->exists hp,Yn s hp/\88<=w2n tab/\w2n tab+88<=w2n hp/\ forall b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YU b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp&old&fresh&H&_&_&_&_&_&_&_&Tx&_&Gr&_).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybo s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yq q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YV q(Yq q)88)by(left;split;reflexivity).
destruct(YhH s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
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
Import Parameters.
Import QDu Qa0 QaT Qat Qab QN QT QJ QZ Qau QbA Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb53 Qa7 Qau Qdi QaC Qao Qaa QMU Qa0.
Import Parameters.
  Lemma Yes4 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->journal_header s tx a ->w2n a+8<=scratchStart/\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp&old&fresh&warm&H&_&Lim&_&TF&FM&MF&FH&_&Ts&_&Tx&_&Group&_&Bounds)(j&tb&Ij&Gj&Ca).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybo s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yq q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YV q(Yq q)88)by(left;split;reflexivity).
destruct(YhH s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold YU in Sep.
pose proof YeSv;rewrite<-Tq in*;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite Yo in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yes5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->journal_header s tx a ->YH child ->forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo&Hi&_)off Off Eq.
destruct(Yes4 s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc&_).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb55.
Module Qb56.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qck Qat Qks Qeh Qaud Qie QhN QcJ QbC Qau Qar Qa7 Qdr QbW QQ QG QT QJ Qac Qae Qad QeM.
Open Scope N_scope.
Import Qwl Qb4v Qb4w Qb4z Qb50.
  Theorem Yes6 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya2 t bs pl rows n bo arr tx log builder/\ YoQ t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdC(Ybz bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeE s hp directory parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(YnP s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true))by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(Yd2z s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Yp0 s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBE s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y5a _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(YhH _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(Yerh s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
destruct(proj1(proj2 Ix)hp os fs OldHp Block Tx Full)as(sindex&SGlobal&_&_&SReady&_).
refine(Yern s t hp top directory parts parts records zones ceiling index sindex Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(YhH _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes sindex)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(YhH _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
Qed.
Theorem Yes7 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya2 t bs pl rows n bo arr tx log builder/\ YWb t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(Yers s hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(Yes6 s t hp top bs pl rows n bo arr tx log buf cell directory floor(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(Yerr t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import Qte QavI QGs Qab Qan Qag Qbs.
Example empty_storage_global:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family YgK)[Yaf true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yes8 {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgK s ->Ya2 s bs pl rows n bo arr tx log builder ->YWb s bs pl rows n bo arr tx log buf cell directory floor ->w2n YG<=w2n bs ->evaluate(YgK,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ YWb t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
assert(NamesS:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]++[Yaf true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK&Key).
exact(Yap _ _ OK(YgK,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(Yes7 s t hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)NamesS).
Qed.
End Qb56.
Module Qb57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QEz Qb4z.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya2(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yerq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
End ActiveAccountLookup.
End Qb57.
Module Qb58.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEz Qbs Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QKk Qb4z Qb57.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
End ActiveAccountLookup.
End Qb58.
Module Qb59.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QEz Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qp8 Qb4z Qb57 Qb58.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
End ExternalCode.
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
Import lemmas.
Import Qbh Qau QbM Qa7 QaT.
Open Scope N_scope.
Import Parameters.
Import Qat Qfq QbW Qd0.
Theorem Yes9 {F}(s:state 64 F)lo buf hp:sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->exists account storage(cut:word 64),FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq account)) /\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq storage)) /\ Yav account=28/\Yav storage=60/\YaC s hp account/\YaC s hp storage/\ (forall b n,YV account b n ->w2n lo<=w2n b/\w2n b+n<=w2n cut) /\ (forall b n,YV storage b n ->w2n cut<=w2n b/\w2n b+n<=w2n buf).
Proof.
intros Low Fit(acct&_&A&_&stor&NameA&B&Ea&stop&NameS&C&Es&End).
change(w2n stop<=w2n buf)in End.
destruct(YclM s acct stor(Build_record_table 0 28 32 32)ltac:(lia)ltac:(split;[change(Ylf 28);unfold Ylf;tauto|split;[vm_compute;discriminate|reflexivity]])Ea)as(ra&AddrA&SizeA&_&ReadyA).
destruct(YclM s stor stop(Build_record_table 0 60 64 32)ltac:(lia)ltac:(split;[change(Ylf 60);unfold Ylf;tauto|split;[vm_compute;discriminate|reflexivity]])Es)as(rs&AddrS&SizeS&_&ReadyS).
assert(Lift:forall r h,YaC s h r ->w2n h<=w2n hp ->YaC s hp r).
{ intros r h(Base&Width&Wide&Content)Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf3 s s h hp _ _ _(table_lanes r)_ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(Ydn s stor ra b n ReadyA Seg)as(L&H);rewrite AddrA in L;lia.
- destruct(Ydn s stop rs b n ReadyS Seg)as(L&H);rewrite AddrS in L;lia.
Qed.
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
Import lemmas.
Import Qat QDk Qau Qa7 Qar Qae QbC Qa0 Qbh Qde QaT Qbk QJ Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg QaP QbW.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qmv QW9 QatH QatJ Qoq Qar QatK QauZ Qaua QeV Qke Qjs Qauc QauR Qdr QDN QT0 Qju Qlr Qb4t Qcy QbW.
Import Qb4u QbC Qfq Qb5A Qat.
  Theorem YesA {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->initialized_builder_tables s builder buf builder_rows ->Yd1 s hp(Ybz bs pl rows n log bo arr(BuilderArena builder)hp)members ->exists r,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\ Yav r=60/\w2n builder<=w2n(Yq r) /\YaC s hp r/\Yau(YNZ bs hp members)r/\ Yau(fun b len=>b=buf/\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(Yes9 s builder buf hp ltac:(unfold sourceBase in*;lia)Fit Tables)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_&_&_&C).
destruct(YhH s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(Yq st)88)as(_&_&_).
- left;split;reflexivity.
- destruct(Ss(Yq st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,YV st b len ->w2n builder<=w2n b/\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(Yq ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:Ybz bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))by(unfold Ybz;cbn[YqT builder_base];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(Yq st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L&H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer&In&PeerSeg)]].
+left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+right;lia.
+destruct(proj1 Group peer In)as(_&Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YU in*;lia.
- intros b len c k(-> & ->)Seg;right;specialize(Floor c k Seg);lia.
Qed.
  Definition YesB {F}(s:state 64 F)bs(arr:word 64):=exists hp buf r,Yn s hp/\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\Yav r=60/\w2n arr+128<=w2n(Yq r) /\ YaC s hp r/\Yau(fun b len=>b=buf/\len=64)r/\ forall items,List.Forall2(YaU s bs)(block_rows++[YaJ])items ->(forall q,List.In q items ->YaC s hp q) ->Yau(YNZ bs hp items)r.
Theorem YesC {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->YGD s bs pl rows n bo arr ->YesB s bs arr/\builder_indices_apart s.
Proof.
intros Low Before(hp&log&builder&buf&items&H&J&Buf&Tables&Start&Fit&Bl&Gr&ND&Bounds).
destruct(YesA s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
split;[|exact(YerZ s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite<-(Yvp s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.
    End Qb5B.
Module Qb5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qag QbX Qab Qau Qfq Qat Qa7.
Import alignment.
Import Qfq QbW QIw.
Example fresh_keeps_storage_global:forallb(Qag.entry_ok(Yaf true)Ye7Z)(functions guestAst)=true/\ keeps_key(Yaf true)Ye7Z Qc0.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
  End Qb5C.
Module Qb5D.
Import Qai.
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
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG Qd9.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qan Qag QbX Qab Qay Qbh Qau Qfq QbM Qa0 Qat QbC QcJ QjB Qd9 Qa7.
Import alignment.
Import QIF QIG Qck Qfq Qar QhQ Qcy QbW QIw Qdr QfN Qju QlK Qaud QeJ Qeo Qie QDN QauG Q4h QbM Qa7 Qb4o Qog Qb5B Qb5C Qb4t Qb5A QeW.
  Definition YesD {F}(s:state 64 F)hp segments records zones:=forall r,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) ->YaC s hp r ->YuP segments records zones r.
  Definition YesE {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones, (YcV s hp directory segments records zones/\ Ymj s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrm s bs pl rows n bo arr tx log builder buf segments records zones/\ YwS directory records zones floor/\floor<=w2n hp/\ YTm segments records zones bs tx buf cell) /\ YerJ s bs pl rows n bo arr tx log builder buf segments records zones.
Theorem YesF {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr ->YGD s bs pl rows n bo arr ->exists hp directory last buf,let parts:=Y7m directory last hp in YesD s hp parts(fun _=>False)(fun _ _ _ _=>False) /\ YcV s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ YwS directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y4U s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcI parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcI parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcI parts(fun _=>False)(fun _ _ _ _=>False)(YD bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcI parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp&log&directory&buf&items&H&Journal&Buf&Built&Place&Fit&Rows&Group&Unique&Bounds).
destruct(Ye7l s directory buf hp Built ltac:(lia))as(last&Name&Index&Gap&After&Empty).
set(parts:=Y7m directory last hp).
assert(Located:88<=w2n directory/\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->YcI parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(Yes9 s directory buf hp ltac:(unfold sourceBase in*;lia)Fit Built)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(LastAc:last=Yq ac).
{ destruct YerX as(Nf&_);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(Yq ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(Yq st))by(destruct(Ss(Yq st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:Yq r=Yq st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(YtS s hp r Ready b len Segment)as Earlier.
pose proof(YhH _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite E0 in Earlier;unfold parts,Y7m;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+intros b len(L&S&E&_);auto.
+split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+split.
*intros old B R;destruct(Yvp s hp hp bs _ items old Rows B(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready&Apart).
pose proof(YhH _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
assert(S:Ybz bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold Ybz;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y7m,YU in*;destruct A;repeat split;try lia.
*intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yq r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yq r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(YtS s hp r Ready b len Segment)as Earlier.
pose proof(YhH _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+split.
*apply Protected;unfold parts,Y7m,sourceBase in*;repeat split;lia.
*split.
-- apply Protected;unfold parts,Y7m;repeat split;lia.
-- split.
++apply Protected;unfold parts,Y7m;unfold sourceBase in Low;repeat split;lia.
++intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YG)with 2701132496 in Floor.
unfold parts,Y7m,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
  Theorem YesG {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YIr s bs pl rows n bo arr ->YcV s hp0 directory parts records zones ->Y4U s hp0 bs parts records zones ->YesB s bs arr ->YesD s hp0 parts records zones ->YwS directory records zones floor ->floor<=w2n hp0 ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->YcI parts records zones bs 80 ->YcI parts records zones cell 8 ->YcI parts records zones keybuf 64 ->YcI parts records zones(YD bs)52 ->exists tx log,Yn s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\ Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ YesE t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(Ytq start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPm start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YclN t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YcxZ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(YcxT s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.
destruct(Ye9C start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yn in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=Yqg parts hp stop).
assert(Progress:YpS hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->YcI more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:Ya2 t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(YcxP s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs&bufs&st&Hs&Bufs&SIndex&SWidth&SOrder&SReady&SScratch&SApartAll).
unfold Yn in Hs;rewrite H in Hs;injection Hs as<-.
rewrite Buf in Bufs;injection Bufs as<-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yvp t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yvp t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists st;split.
+rewrite(Yap _ _(proj1 fresh_keeps_storage_global) (_,s)(YJ _ _(proj1 M)_ _ At)(proj2 fresh_keeps_storage_global)_ _ Run);exact SIndex.
+split;[exact SWidth|split;[exact SOrder|split]].
*destruct SReady as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp stop _ _ _(table_lanes st)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YhH s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YA in Cell;apply Cells;lia.
*split.
2:{ exact(conj SScratch(YeBD s hp st parts records zones more records zones SReady(SView st SIndex SReady)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(SApart b len c k(or_introl Pfx)Seg).
-- exact(SApart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YclP t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydn t hq q b len Rq Sq);pose proof(Ydn s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeBD s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier)) (proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(YclP t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(YtS t hq q Rq b len Seg)as Low.
pose proof(Ydn t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YZd hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YZd hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YZd hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YZd hp parts records zones more records zones(YD bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yvp t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yvp t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yap _ _(proj1 fresh_keeps_index_global) (_,s)(YJ _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YhH s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YA in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeBD s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YclP t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydn t hq q b len Rq Sq);pose proof(Ydn s hp r c k Ready Seg);right;lia.
Qed.
End Qb5D.
Module Qb5E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar Qay Qcb Qc0 Qck Qat QG QN QT QJ Qaf QQ Qai Qae QaD.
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
Import Qdr Qeo Qog QqC QhQ QcD QJ Qae Qai Qab QQ QG QN QT Qaf Qag.
Open Scope N_scope.
Import Qcb Qdr QeJ QcD QhQ Qeo Qog Qau QIw QjB Qb5C Qb4u QbM Qol Qb4v Qb4z Qb5D Qb5B.
  Definition Y8l {F}(s:state 64 F)bo arr pl rows n bs cell:=Ye9u s pl rows n bs/\(exists idx,YFl s bo arr idx) /\YIr s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcV s hp directory parts records zones/\ Y4U s hp bs parts records zones/\ YwS directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YD bs)+64<=w2n arr+128/\ YcI parts records zones bs 80/\ YcI parts records zones cell 8/\ YcI parts records zones keybuf 64/\ YcI parts records zones(YD bs)52/\ YesB s bs arr/\YesD s hp parts records zones/\builder_indices_apart s.
Lemma YesH {F}(s:state 64 F)bo arr pl rows n bs cell:Y8l s bo arr pl rows n bs cell ->YbR s bo arr pl rows n bs cell.
Proof.
intros(A&B&C&hp&directory&parts&records&zones&keybuf&floor&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&_).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.
Lemma YesI {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YesE s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->YWb s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones& (Dir&Snap&Ix&Floor&Bound&Regions) &St)Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.
  Lemma YesJ {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->YIr s bs pl rows n bo arr ->YesB s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run(hp&log&buf&old&ai&H&_&_&_&_&_&_&_&_&_&Ga&_&_&Ra&_) (hs&bufs&si&Hs&_&Gs&_&_&Rs&_)Ap.
unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
destruct(Ytq start s t lower M B At U P Cut Run)as(base&Hb&_& (_&Dom&Byte&Older)).
unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
assert(Kept:forall r,YaC s hp r ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(Ydn s hp r b len R Seg)as(L&E);pose proof R as(Lo&_).
apply Older;unfold YA in Cell;unfold sourceBase in Lo;lia. }
exact(Yerc s t ai si hp hp hp hp Ap Ga Ra Gs Rs(Yap _ _(proj1 fresh_keeps_index_global)(_,s)Code(proj2 fresh_keeps_index_global)_ _ Run)(Yap _ _(proj1 fresh_keeps_storage_global)(_,s)Code(proj2 fresh_keeps_storage_global)_ _ Run) (Yere s t hp ai Ra Dom Byte(Kept ai Ra))(Yere s t hp si Rs Dom Byte(Kept si Rs))).
Qed.
Theorem YesK {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YTj system)s ->evaluate(YTj system,s)=(Some(panSem.Return rv),t) ->Y8l s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YTj system)s(Ydm system)mid/\ evaluate(Qc0.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydm system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya2 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ YWb mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaE Qc0.fresh_tx_call(Ydm system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(Ye9z start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(YesH s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key&SIx&SView&Apart).
destruct(YesG start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views SIx SView Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(YesI _ _ _ _ _ _ _ _ _ _ _ _ _ Active(YesJ start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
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
Import SourceSemantics Parameters.
Import Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QEz Qb4z.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya2(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yerq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
  End ActiveAccountLookup.
End Qb5F.
Module Qb5G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEz Qbs Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Import Qb5F.
Local Opaque evaluate Yi guestAst.
Import QKk Qb4z Qb57.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
  End ActiveAccountLookup.
End Qb5G.
Module Qb5H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QEz Qdr Qat Qck Qay QDu Qab QN QT QJ.
Open Scope N_scope.
Import Qb5G.
Local Opaque evaluate Yi guestAst.
Import Qp8 Qb4z Qb57 Qb58.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
  End ExternalCode.
End Qb5H.
Module Qb5I.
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
Import Qp8 QEz Qck Qat QjD QavR Qan Qb7 QG QN QT QJ Qaf QQ QY Qai Qab Qah QcQ QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Import QavS Qb57 Qb58 Qb59.
  Import Qb5H Qxv Qar Qg5 Qhu.
  Theorem YesL input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out after_block_read u ->Ya2 u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->forall a,YA tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
destruct(YFp input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YkD u fin a0 res(YJ _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
End Qb5I.
Module Qb5J.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck QhH Qay.
Import alignment.
Import Qazd Qb52 Qb53 Qez Qct QhH Qar.
  Theorem YesM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ (forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcJ addr(record_key_size row)a ->exists b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len/\YA b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YeZM en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peer&Words).
split;[change(Ya2(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j&tab&Ij&Gj&Cx);change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab x Ir);[change(Yj(Yl en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(Yerx s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity)Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qb5J.
Module Qb5K.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qaby Qck Qay QDg Qts Qdr Qie QpV QauW QauY QfN QT0 QcJ QbC Qxa Qb4v Qb4x.
  Import Qb53 Qb54 Qb5J QhH Qaa.
  Theorem YesN {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YD bs in mapped s ->YcV s hp tab segments records zones ->Ya2 s bs pl rows n bo arr tx log builder ->Yera s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymj s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YxC segments buf 52 ->Ye9Q records zones buf 52 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\YpS hp segments records zones more records zones/\YcV t top tab more records zones/\ Ymj t top bs pl rows n bo arr tx log builder more records zones/\Ya2 t bs pl rows n bo arr tx log builder/\ Yera t bs pl rows n bo arr tx log builder keybuf more records zones/\YLX s t bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall a,YA tx 72 a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
refine(YeB2 s t hp tab segments records zones buf rv(fun x stop more=>Ymj x stop bs pl rows n bo arr tx log builder more records zones/\ Ya2 x bs pl rows n bo arr tx log builder/\ Yera x bs pl rows n bo arr tx log builder keybuf more records zones/\YLX s x bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\ (forall a,YA tx 72 a ->memory x a=memory s a) /\ (forall a,journal_header s tx a ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&TxKept&HdKept).
assert(Keep:YdS x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ye9a x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y6M x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(Yerg x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y6M s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(Yerg s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ye9a s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeB5 u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd5x u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(Yero u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split.
++intros a L E.
destruct(Yd5x u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
assert(Prefix:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
++split.
**intros a In.
destruct(Yd5x u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
**intros a(j&tb&Ij&Gj&Ca).
destruct(Yes3 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(YesM u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&_&Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in*;rewrite W;[exact Gj|right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
End Qb5K.
Module Qb5L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QH2 QvZ Qeo Qeh Qdr Qat Qck Qay QDu Qez QFV QjH QcQ QaW Qab QhD QaY Qxv Qb7 Qah Qan QpQ Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb53 Qb5F.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QEz Qb4y Qb4z.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya2(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yerq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
  Theorem YesO {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,Yery bs tx x y ->observe x ->observe y) ->mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->active_catalog_pair y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(Yes2 x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaE(Yd5 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnA opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd2x _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqj _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaE(Y9h true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Yj6 _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YesP input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yery bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YesO s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd5n input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeE en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvq en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCa input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(Yerp input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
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
Import SourceSemantics Parameters.
Import QEz Qwl Qte Qfn Qaw QbB Qbs Qdr Qat Qck Qay QDu QcQ Qab QhD Qb7 Qah Qan Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb5F Qb53 Qb54 Qb5L Qb5G Qae.
Local Opaque evaluate Yi guestAst.
Import QKk Qb4z Qb56 Qb57.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
  Theorem YesQ input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yery bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwG in Run,Site,Witness.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YesP bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgK b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yab _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(Yes8 start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low&Early)|[(Lo2&Hi2)|(j&tb&Ij&Gj&Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(Yes3 b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' &Hp' &_&Hi' &_).
unfold Qae.Yn in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as<-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qb5M.
Module Qb5N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QHY QeJ QtZ QEz Qfn QeW Qdr Qat Qck Qay QDu QcQ Qab QhD Qb7 Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb5G Qb53 Qb5K Qb5M Qb5H.
Local Opaque evaluate Yi guestAst.
Import Qp8 Qb4z Qb57 Qb58.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ YWb s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
  Theorem YesR input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YsP s ->active_catalog_pair s ->evaluate(YsP,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\ Yery bs tx s t.
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(YoU input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yv0 input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YesN s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_&_&TxK&HdK).
split.
2:{ intros a[(Low&Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(YdZ2 s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcI parts records zones b n ->YcI more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YTm in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YesS input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yery bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YesQ bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsP,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YesR input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yj6 _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qb5N.
Module Qb5O.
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
Import Qp8 QEz Qck Qat QjD QavR Qan Qb7 QG QN QT QJ Qaf QQ QY Qai QU Qay Qab Qah QcQ QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Import QavS Qb4z Qb57 Qb58 Qb59.
  Import Qb5H Qxv Qar Qg5 Qhu Qb5I Qb5N Qb53 Qb54 Qaa Qae QbC QcJ QZ.
  Lemma YesT {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:Ya2 s bs pl rows n bo arr tx log builder ->journal_header s tx a ->exists hp,Yn s hp/\w2n bs+80<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros G(j&tb&Ij&Gj&Ca).
destruct(Yes3 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp&H&Lo&Hi&Ap).
assert(Pre:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem YesU input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out after_block_read u ->Ya2 u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YesT u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp&Hp&Lo&Hi).
pose proof Tables as(hp' &os&fs&Hp' &_&High&_&_&BsG&_).
unfold Yn in Hp,Hp';rewrite Hp in Hp';injection Hp' as<-.
destruct(YFp input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
apply(YkD u fin a0 res(YJ _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
Lemma YesV {F}(x s:state 64 F)tx a:w2n tx+72<dimword 64 ->(forall b,YA tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j&tb&Ij&Gj&Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold Yj in*;rewrite K;[exact Gj|unfold YA;rewrite Yo by lia;lia].
Qed.
Theorem YesW input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out ext_body s ->Ya2 s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->YWb s bs pl rows count bo arr tx log buf cell directory floor ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (Ya2 t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\ YWb t bs pl rows count bo arr tx log buf cell directory floor) /\ forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs&os&fs&Hs&_&HighS&_&TxS&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(YesS bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>forall a,YA tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+exact(eq_trans(Keep a(or_intror(or_intror(YesV x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn&_)WTime Witness Seen a[In|Ha].
+rewrite<-(Seen a(or_introl In));exact(YesL input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+rewrite<-(Seen a(or_intror Ha));exact(YesU input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(YesV en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qb5O.
Module Qb5P.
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
Import Qp8 QEz Qat QjD QavR QN QT QJ Qab QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Import QavS Qb57 Qb58 Qb59.
  Import Qb5H Qb5O Qb53 Qar Qab.
  Definition YLb {F}(x y:state 64 F)(tx:word 64):=forall a,YA tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma YLc {F}(x y z:state 64 F)tx:w2n tx+72<dimword 64 ->YLb x y tx ->YLb y z tx ->YLb x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(YesV y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma YesX {F}(x y:state 64 F)tx:Yl y=Yl x ->YLb x y tx.
Proof. intros E a _;change(memory(Yl y)a=memory x a);now rewrite E. Qed.
Lemma YesY {F}(x y:state 64 F)tx:memory y=memory x ->YLb x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma YesZ {F}(x:state 64 F)tx:YLb x x tx.
Proof. intros a _;reflexivity. Qed.
End Qb5P.
Module Qb5Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QaE Qa7 Qde QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL QwT Qiq QaE Qad Qbb QbJ QjZ Qkz QeN QCA Qaa Qom.
Import alignment.
Import Qey QaP QvH QoA Qbb QHr Qbk.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha Qa0 QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker QAH.
Import Qab Qau QaC QcI QPQ QaL QQT QQw QRS Qbh QJU QPg.
Import QQD QRN QbA QR8 QSn QPH QRB QSy QL1 QR5 Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp Qxr QaT Qa0 QTc QDz QOV Quw QTn QFJ QIl QGE QjZ QCy QRp Qm4 QSq Qazs QTo QAx QQU QMA QKv Qar QwT Qaa Qbs Qey Qbi Qazt Qazv Qb0n Qb0o Qla.
Local Opaque Yi guestAst evaluate.
  Definition Yesa {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbN/\ YQj s tx floor log kbuf address prior(w2n rn) /\ Ytr s log(w2n rn)(YwZ s tx address prior) /\ YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\YuG s tx log/\ YuZ s bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,Ygm prior p ->exists q,List.In q L/\Yq q=p).
  Definition Yesb(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):= (b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YP) \/exists q,List.In q G/\YV q b len.
    Theorem Yesc {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in YgV en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydc en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(inners++items) /\YV q b len) ->YA b len x ->memory fin x=memory en x) ->YgV fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\ YuZ fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Gall:Ydc fin stop owns(inners++items)).
{ apply(Yls en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:YgV fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YeWz en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(YxE fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yde fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybj fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yy3 fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yy3 fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yy3 fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YP a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yq r) ->YaR s hp r ->YV r b len ->YA b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,Ygm rws ptr<->Ygm prior ptr) ->Yq outer=address ->Ynr s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->YV r b len ->YA b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64)off:w2n i<YbN ->w2n log+YP<=dimword 64 ->off+8<=32 ->Yj t(YhA log i)off=Yj s(YhA log i)off.
Proof.
intros I Fit O;destruct(YyS log i I Fit)as(Ps&Es);unfold Yj;apply Keep;right;right;right.
unfold YA;rewrite Yo by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->Yj t tx off=Yj s tx off.
Proof. intros Fit O;unfold Yj;apply Keep;right;left;unfold YA;rewrite Yo by lia;lia. Qed.
Lemma rjk_afootW c r:YlH s log c hp r ->c<=YbN ->w2n log+YP<=dimword 64 ->YlH t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key&K8&st&A1&A2&B1&B2&Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
  Theorem Yesd rn o2 f2 w2:FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=YbN ->YQj s tx floor log kbuf address prior(w2n rn) ->Ytr s log(w2n rn)(YwZ s tx address prior) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log -> (forall p,Ygm prior p ->exists q,List.In q L/\Yq q=p) ->YgV t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->YuZ t bs pl rows n bo arr tx log builder msg fence first L ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yesa t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Yde s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:YuG t tx log).
{ apply(YeXG s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yde s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeIr s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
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
End Qb5Q.
Module Qb5R.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb5Q QTc QFJ Qey QcD QbC QcJ QbS QaC Qau Qm4 QaE QIl Qwi Qdg QZ.
Import ListNotations.
Open Scope N_scope.
Theorem Yese {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:YgV s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->YQj s tx floor log kbuf address[]0 -> (forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab/\Yej s tab) ->Yesa s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:YS bs pl rows count bo arr tx log builder fence first log YP).
{ unfold YS,Yai,YdC,Ybz,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=YeXZ s bs pl rows count bo arr tx log builder msg fence first(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))Own Count Empty).
unfold Yesa;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj(N.le_0_l _)(conj Directory(conj(YeJF _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);exact Group.
- intros p(q&Bad&_);contradiction.
Qed.
End Qb5R.
Module Qb5S.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb5Q QaL QaC Qau Qm4 QaE Qwi Qdg QZ.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import Qb5R QaxR QaT QbA Qa0 QaK Qa7 QaP QKv QAH.
Theorem Yesf {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:Yc7 s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+YP<=w2n address ->FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yj s tx 32=Word address ->Yao s address 24(n2w 0) -> (forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab/\Yej s tab) ->exists hp old fresh warm,Yesa s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybo s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yao s tx 32(Yq outer))in Slot.
assert(address=Yq outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
destruct(YeIf s hp outer(proj1(proj1 Group outer I))Zero)as(Row&Empty&Terminal).
assert(Dir:Ynr s tx hp log kbuf outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
exists hp,old,fresh,warm;refine(Yese s bs pl rows count bo arr tx floor log kbuf(Yq outer)builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y6n s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));[lia|intros i Lt;lia|apply YeIz|intros r[]].
Qed.
End Qb5S.
Module Q9t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDu Qck QaT Qat Qab QN QT QJ QZ Qau QaK Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb53 Qb54 Qa7 Qau Qdi QaC Qao Qaa.
Import Parameters.
  Import Qb55 Qb5P Qb53 Qb5O Qb54 Q6S Qdg QaK QaE Qwi Qaa Qar QaC.
Definition Yesg {F}(x:state 64 F)(log:word 64):=FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
  Definition YGw {F}(x:state 64 F)(tx log address:word 64):=Yesg x log/\w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\w2n address+88<=scratchStart/\ Yj x tx 32=Word address/\Yao x address 24(n2w 0) /\ forall off,List.In off[16;48;64] ->exists tab,Yj x tx off=Word tab/\Yej x tab/\w2n tab+88<=scratchStart.
Lemma Yesh {F}(m after x:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns address: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV after bs tx msg fence first owns ->Ya2 after bs pl rows n bo arr tx log builder ->YNj after tx log address ->YLb m after tx ->YLb m x tx ->memaddrs x=memaddrs after ->Yesg x log ->YGw x tx log address.
Proof.
intros Cover Own G(AF&LF&_&_&_&Slot& (Dm&Leaf) &Roots)Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,YA tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':YA tx 72 a \/journal_header m tx a)by(destruct H as[In|Ha];[left;exact In|right;exact(YesV m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->Yj after tx j=Word tab ->off+8<=88 ->w2n tab+88<=scratchStart/\Yj x tab off=Yj after tab off).
{ intros j tab off Ij Gj Off.
destruct(Yes3 after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp&_&Lo&Hi&_).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->YA tab 88(tab+n2w o)%w)by(intros o O;unfold YA;rewrite Yo by lia;lia).
split.
- destruct(Yes4 after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S&_).
rewrite Yo in S by lia;lia.
- unfold Yj;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->Yj x tx off=Yj after tx off).
{ intros off O;unfold Yj;apply K;left;unfold YA;rewrite Yo by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto)Slot ltac:(lia))as(AS&A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p&Gp&Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS&P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yej in*;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma Yesi {F}(x y:state 64 F)tx log address:YGw x tx log address -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YGw y tx log address.
Proof.
intros((Z&J&C) &AF&LF&AS&Slot& (Dm&Leaf) &Roots)Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->Yj y tx off=Yj x tx off).
{ intros off O;unfold Yj;apply Low;rewrite Yo by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold Yesg;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold Yj in*;rewrite Low;[exact Leaf|rewrite Yo by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p&Gp&Rp&PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yej,Yj in*;rewrite Low;[exact Rp|rewrite Yo by lia;lia]|exact PS]].
Qed.
End Q9t.
Module Qb5T.
Import QaU Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao QQ Qbs Qab.
Import QJ.
Open Scope N_scope.
Import Qfd QeR.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qm4 Qat QyY QkO Qa2 Qer QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:forallb(fun k=>forallb(preserves_key k 7)Y5c)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yesj {F}(s t:state 64 F)op fuel r:mapped s ->Ya s(strlit "op")op ->Yxl YcP fuel op=true ->evaluate(dispatcher,s)=(r,t) ->Yah r ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(Yd8S dispatcher s P _ YcP _ M fuel op s t r Check Arg(reached_root _ _)eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YCi f Checked))as K.
exact(eq_trans(YbL key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
End Qb5T.
Module Qb5U.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qat Qa2 Qer.
Import Qb5T ProtectedGlobal.
Example push_rollback_keys_checked:forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qb5U.
Module Qb5V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp QAx QRT.
Local Opaque Yi guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
  End ChildArm.
End Qb5V.
Module Qb5W.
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
Import QJ Qab QT QN Qfx.
Open Scope N_scope.
Import Parameters.
Import QfC QaI Qa5 FrameIterationWork Qb8 QaR Qbr.
Local Opaque Yi guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,Yl y=Yl x ->J x ->J y.
    End RollbackDriver.
Lemma Yb3g:driver=Dec(strlit "go")One(Const(n2w 1))(Seq Yb7(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yesk {F}(u:state 64 F)w:eval u Yaq=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->Yan Yaq u=true.
Proof.
intros G N C;unfold Yan;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
  Theorem Yesl {F}(s:state 64 F)p a:reached driver s p a -> (p=driver/\a=s) \/(p=Seq Yb7(Return(Const(n2w 0))) /\a=Yc8 s) \/p=Return(Const(n2w 0)) \/ (p=Yb7/\driver_prefix s a) \/exists x,driver_prefix s x/\Yan Yaq x=true/\reached YR(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> &Px)|(x&Px&On&Rx)]]]].
+rewrite Yb3g in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _|-_=>cbn in H;injection H as<- end.
right;left;split;reflexivity.
+inversion C;subst.
*right;right;right;left;split;[reflexivity|constructor].
*right;right;left;reflexivity.
+inversion C.
+change(child_run(While Yaq YR)a0 q u)in C;inversion C;subst.
*right;right;right;right;exists a0;split;[exact Px|split;[eapply Yesk;eassumption|apply reached_root]].
*right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue|-_=>destruct O as[E0|E0];subst end; [|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(Y9N _ _ _ H)end].
eapply prefix_next;[exact Px|eapply Yesk;eassumption|eassumption].
+right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qb5W.
Module Qb5X.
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
Import QJ Qab QT QN QU Qfx.
Open Scope N_scope.
Import Parameters.
Import QaZ FrameIterationWork QNM QgB QJ3 QdQ Qge Ql3.
Local Opaque Yi guestAst evaluate.
  Theorem Yesm {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->exists ep,reached Ybq mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\ (Ya fin(strlit "go")(n2w 0) \/ (eval ep YlE=Some(ValWord(n2w 0)) /\reached Ybq mid Yf8 ep/\evaluate(Yf8,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzZ YHO panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya1 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya1 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybq mid YHO mid).
{ change(reached(If YzZ YHO panLang.Skip)mid YHO mid).
eapply reached_child;[apply reached_root|exact(branch_run YzZ YHO panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybq mid(Seq epilogue_call YWy)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybq mid YWy ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YWy in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep YlE)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(YbMN ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run YlE YoN Yf8 ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qb5X.
Module Qb5Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq QaE Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QaC QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp.
Import QAx Q7W Qb5V Qaz8 FrameIterationWork QaI Qbr Qa5 QaR.
Local Opaque Yi guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End DriverRollback.
End Qb5Y.
Module Qb5Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QbL Qao.
Definition Yesn {F}(s:state 64 F):=exists ev rec,empty_word s/\YE s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
End Qb5Z.
Module Qps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qq9 Qfi QgI QbW Qae Qaa Qavv Qadb QFg Qdj QaG Qai Qao Qa2 ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yy1:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)Yyr)Yy1=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeso {F}(start h t:state 64 F)lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YkN h ->lower<=clock h ->YH child ->YE h child ->Ya h(strlit "msg")msg ->YBb h ->evaluate(YkN,h)=(Some(panSem.Return rv),t) ->owns fence(w2n first-w2n fence) ->registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbG h msg -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG t msg) /\ forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(YeER start h t lower child msg rv Yy1 registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(proj1 Heat)as(hp&old&fresh&warm&Ptr&Al&High&_&_&_&MsgEnd&End&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(YHp h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp(path_mapped _ _ _ _ M At)Heat Ix Region Ptr Top Al(conj(N.le_refl _)High) (fun k I=>Keys k(or_intror I))Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qps.
Module QS6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qmn QmB QZ Qi0 QaU Qps QDG QgT.
Definition Yesp {F}(s t:state 64 F) := (forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))Yy1=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yesq {F}(s t:state 64 F)ev base sp cap fp top r:mapped s ->YH ev ->YE s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yesp s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+split.
*intros k In;exact(globals_check_sound k _(YvL k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*intros a Before;apply(Y0f s t ev base cap sp rv M Fr Ev Base Sp Cap Room(proj2 Limit)ltac:(lia)Width Run a).
-- left;lia.
-- exact(YqX ev 16 a Fr ltac:(lia)ltac:(lia)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*pose proof(Yd8a s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _(YvL k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QS6.
Module QQ3.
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
Import Qbw QaG QJ QN QT QS6 Qps Qao Qcd QQ ProtectedGlobal Qag QfH QdH QcK Qbf QdL QeP Qj6 Qyv Qpx QSm QdX Qcl SiteTracker Qco Qnw QaU QzX.
Open Scope N_scope.
Definition Yesr:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition Yess(p:prog 64):bool:=match p with|panLang.Store e _=>match YjY e with Some _=>true|None=>false end|_=>false end.
Local Example helpers_checked:forallb(fun f=>YeV f&&Ynd f&&ev_stores_fit(params f)(Yoy f) &&checked_frame_control Yess(arithmetic_reader 5)(Yoy f) &&forallb(fun k=>globals_check k(routine_keeps_global k 3)(Yoy f))Yy1)Yesr=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yest {F}(x z:state 64 F)f args body ls rt r ev:Ydx Yesr f=true ->mapped x ->YE x ev ->YH ev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yesp(set_locals ls(dec_clock x))z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Fits) &Checked) &Keys).
pose proof(YEJ x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Fits,Checked,Keys.
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros k InK;exact(globals_check_sound k _(YvL k 3)body(proj1(forallb_forall _ _)Keys k InK)en z _(proj1 M)Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y0Q body en P(proj1 M)Yess(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Yda body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(Yb2 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[Yess]in Good;try discriminate Good.
destruct(YjY e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YDs _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(YBk _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yaj _ _ Closed body en _ _(proj1 M)Keep(Yaa _ _ _ _ At)))as G.
rewrite(Yd8s u e k ev dst Off(eq_trans G Ev)Dst).
apply(YcLy ev a(w2n k)(flatten val)Record).
*rewrite<-LENGTH_length;exact(YeQA body en u(params f)e e0 k val Fits(Qyv.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val).
*left;destruct Record;lia.
Qed.
Definition Yesu f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem Yesv {F}(x z:state 64 F)f args body ls rt r:Yesu f=true ->mapped x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yesp(set_locals ls(dec_clock x))z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,Yb5J f key/\~List.In key Yy1/\YeV f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5H key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End QQ3.
Module Q9k.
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
Import QyQ.
Open Scope N_scope.
Import QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qhj QQ QbL Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal QU Qae QQ.
Import Parameters.
Import Qf0 Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import Qhj Qaa QbL QS6 QJI Q6K QcF.
Lemma Yesw {F}(s t:state 64 F)child rec err ret:mapped s ->empty_word s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return ret),t) ->Yesp s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(YoS s t child rec err ret YrQ handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
split;[intros k In;apply Keys;cbn in*;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom&Top&_);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yesx {F}(p:prog 64)(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop) (watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yesp s t ->evaluate(p,s)=(r,t) ->Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(Keys&Words)Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_&_&Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Q9k.
Module Q2i.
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
Import Qbw QaG QJ QN QT QS6 Qps Qao Qcd QQ ProtectedGlobal QfH QdH QcK Qj6 SiteTracker QaU.
Open Scope N_scope.
Import QbL QQ3 QeR Qhj Q9k Qb5Z Quj Qbz.
Inductive finish_action:=finish_free|finish_local|finish_stack|finish_copy|finish_exception|finish_other.
Definition YAY f:=if Yesu f then finish_free else if Ydx Yesr f then finish_local else if bool_decide(f=strlit "stack_push")then finish_stack else if bool_decide(f=strlit "memcpy")then finish_copy else if bool_decide(f=strlit "frame_exception")then finish_exception else finish_other.
Definition Yesy {F}(x:state 64 F)args:=forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\scratchStart<=w2n d.
Definition Yesz {F}(x:state 64 F):=exists ev rec,YE x ev/\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Lemma Yet0 {F}(x:state 64 F):empty_word x ->Yesz x ->Yesn x.
Proof. intros E(ev&rec&Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition YQh {F}(x:state 64 F)f args:=match YAY f with|finish_free=>True|finish_local=>exists ev,YE x ev/\YH ev|finish_stack=>exists ev,YE x ev/\YH ev/\Yd8T x ev|finish_copy=>Yesy x args|finish_exception=>Yesz x|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_memcpy))Yy1=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yet1 {F}(x z:state 64 F)f args body ls rt r:mapped x ->empty_word x ->QJ.entry_call x f args body ls rt ->YQh x f args ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yesp(set_locals ls(dec_clock x))z.
Proof.
intros M Empty Enter;unfold YQh,YAY;destruct(Yesu f)eqn:Rel.
{ intros _;exact(Yesv x z f args body ls rt r Rel M Enter). }
destruct(Ydx Yesr f)eqn:Helper.
{ intros(ev&Ev&Fr);exact(Yest x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev&Ev&Fr&base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hi&Lo&Floor&Order).
destruct(YEa x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(Yesq(set_locals ls(dec_clock x))z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(Same:body=Yh guestFn_memcpy).
{ unfold lookup_code in Look;rewrite YdMR in Look;destruct(_&&_)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _(YvL k 6)_(proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x))z r(proj1 M)Run).
- intros a Low;assert(Avoid:YdMS x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N&Bound&D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(YhB _(set_locals ls(dec_clock x))a(proj1 M)(YdMT x args _ ls rt a(proj1 M)Enter Avoid) (Yh guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev&rec&Ev&Cur&Fr&Low&Gap)Run Flow.
assert(Quiet:YeV(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(YcN x z _ args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ D Look)as(err&_&Arg& ->).
exact(Yesw(set_locals ls(dec_clock x))z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Q2i.
Module QRD.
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
Import QJ QN QT Qao Qcd QQ ProtectedGlobal QdH QcK Qj6 SiteTracker QaU.
Open Scope N_scope.
Import QQ3.
Import QU Qa7t QaDB Quj Q2i QaU.
Local Opaque evaluate Yi guestAst.
Definition Yet2 {F}(x:state 64 F)args:=forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.
Lemma Yet3 {F}(x z:state 64 F)args body ls rt r:mapped x ->QJ.entry_call x(strlit "memcpy")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yet2 x args ->Yesy x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(YcN x z(strlit "memcpy")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Run Good)as(v& ->).
destruct En as(vs&Args&Look&_).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YdMR in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(D:Ya en(strlit "dst")d)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbhM en z d n v M D Nn Run)as Len.
assert(Fit:YXX d<dimword 64)by(unfold YXX;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(YbGv en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.
Lemma Yet4 f:YAY f=finish_copy ->f=strlit "memcpy".
Proof.
unfold YAY;destruct(Yesu f);[discriminate|];destruct(Ydx Yesr f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End QRD.
Module QpX.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QJ Qaq Qbm Qaj QN SiteTracker QfC.
Open Scope N_scope.
Import QfU QQ Qac Qbj.
Local Opaque evaluate Yi.
Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,Yx y=Yx x ->P x ->P y.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YhQ root start P p f args.
Theorem Yet5 p:Ye9 leaf callee p=true ->ProofBatch0063.QfU.Yxm root start P p.
Proof.
induction p;cbn[Ye9];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|]end;try discriminate.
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
- rewrite andb_true_iff;intros(K&B);apply ProofBatch0063.QfU.Ydg0;[exact same|exact K|auto].
- lazymatch goal with|- (match ?kind with _=>_ end)=true ->_=>destruct kind as[[dst[handler|]]|]end.
+intro Check;discriminate Check.
+rewrite andb_true_iff;intros(L&K).
apply ProofBatch0063.QfU.Ydg2;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K&Q);apply ProofBatch0063.QfU.Ydg1;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End Lexical.
Theorem YET {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->ProofBatch0063.QfU.Yxm root start P q) -> (forall q f xs,allow f=true ->YN q f xs ->YhQ root start P q f xs) ->Ye9 leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaZ r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.QfU.Yxm root start Lift root).
{ refine(Yet5 root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(Yaa _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YI q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At(Get x Mx B Live)E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(Yaa _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At(Get x Mx B Live)En E Flow). }
intros r t Init E Flow.
exact(Get t(YI _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) (Plan start r t(lr0 _ _) (Pack start M eq_refl Init)E Flow)).
Qed.
Lemma Yqu {F} root(start:state 64 F)p u q v:lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End QpX.
Module Q9g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac Qaq QN QT QfK Qdu Qbf Qaj Qab QG QQ QJ.
Open Scope N_scope.
Import QOW QfU QpX SiteTracker Qac.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->YhQ root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->ProofBatch0063.QfU.Yxm root start P h ->ProofBatch0063.QfU.Yxm root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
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
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.QfU.Yxm root start P(Assign Global k e).
Hypothesis store:forall de dv,YebB(panLang.Store de dv)=true ->ProofBatch0063.QfU.Yxm root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YhQ root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p) ->Ye9 leaf(YFM finish_allow)q=true ->ProofBatch0063.QfU.Yxm root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Ms.
refine(YET q s P leaf(YFM finish_allow)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb2 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QfU.Yxm root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdA _(Yb2 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))E).
Qed.
Theorem Yet6:ProofBatch0063.QfU.Yxm root start P(Yh guestFn_finish_child).
Proof.
refine(checked_finish_phrase(YebA YebC)_ _ return_finish_checked).
intros p Test;destruct(YebD YebC p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YebC h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YebB]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Q9g.
Module Q9u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QAx QRT QOW Q2i QQ3 QyY QN QT QJ Qm4 ProtectedGlobal QcK Qat Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yet7:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yoy f))Yet7.
Local Example nonjournal_finish:forallb(fun f=>match YAY f with|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Import SiteTracker.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End Finish.
End Q9u.
Module Q7Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCh QU QQ QT QN Qa2 QS6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yet8 {F}(call z:state 64 F)child rv:mapped call ->Ya call(strlit "child")child ->YJn(memory call)child 168 264 ->YJn(memory call)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->Yesp call z.
Proof.
intros M Child Ac St Run;destruct(YeWG call z child rv M Child Ac St Run)as(_&Words).
split;[|intros;apply Words]. intros k Member.
refine(YbP k _(YbL k 12) (Yh guestFn_rollback_child_access)_ call z _(proj1 M)Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Q7Y.
Module Qb5a.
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
Import QT QN QU Qa1 Qam QZ QsH QmX Qaz QiN QdA QaM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Lemma Yet9 {F}(s t:state 64 F)src rv:Ya s(strlit "src")src ->Yj s src 24=panSem.Word(n2w 0) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s/\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(YtG s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run;assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply YpX in Run;subst last;split;reflexivity.
Qed.
Lemma YetA {F}(s t:state 64 F)ev child src rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) -> (child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->evaluate(Yvg,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Store&Tail).
pose proof(YaL7 _ _ _ _ _ _(YdJ s _ ev 96 Ev)Store)as Keep.
destruct(Ybl _ _ _ _ Store)as(L&Gl).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
assert(S:Yj u child 136=panSem.Word src)by(unfold Yj;rewrite Keep by exact Apart;exact Src).
assert(N:Yj u src 24=panSem.Word(n2w 0))by(unfold Yj;rewrite Keep by exact Header;exact Count).
destruct(Yre _ _ _ _ _ _ Tail)as(args&b&ls&sh&out&z&Args&Look&Call&End).
change(extra.OPT_MMAP(eval u)[YgT 136;YlK 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(YgT 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(YlK 136))as[srcv|]eqn:R;[|discriminate].
injection Args as<-;pose proof(YtG u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:Ya entry(strlit "src")src)by(unfold Ya;reflexivity);pose proof(Yet9 entry z src out B N Call)as[Same Keys]end.
apply YpX in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem YetB {F}(s t:state 64 F)ev child logs src rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->Yj s child 88=panSem.Word logs ->Yj s logs 8=panSem.Word(n2w 0) ->Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) -> (child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->evaluate(YWi,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl&last&Read&Body& ->).
pose proof(YtG s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&z&N&B& ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in*.
assert(Cl:Ya one(strlit "cl")logs)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YtG one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr&v&P&More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&w& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry Yaaj=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq Yo0 Yvg,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[Yo0 evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:Ya entry(strlit "child")child)by(unfold entry,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(YetA entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qb5a.
Module Qb5b.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qam QaH QaM Qa6 QlW.
Local Opaque evaluate.
Import QiN.
Import Qa3 QaH QJ.
Import Qao QaO Qaj QcY ProtectedGlobal QaP Qgv QPw QcE.
Definition YetC {F}(p tail:prog 64):=forall(s t:state 64 F)parent child ret,code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yi/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\Ya u(strlit "child")child/\ globals t=globals last/\ globals u=globals s/\ (forall a,YBX parent a ->memory u a=memory s a).
Lemma YetD {F} i op q tail:List.In i[64;72;184;192] ->@YetC F q tail -> @YetC F(Seq(YaLA i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Put&Rest).
destruct(Ybl _ _ _ _ Put)as(L&G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
destruct(Next u t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu K Room Rest)as(z&last&T&Mem&Cz&Ez&Chz&Gz&Gs&Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Yx1 _ _ _ _ V)as(w& ->).
destruct(YbS _ _ _ _ _ _(YdJ s _ parent i Ev)V Put)as(_&_&Other).
apply Other,Sep,I.
Qed.
Lemma YetE {F} tail:@YetC F(YaLB tail)tail.
Proof.
do 3(apply YetD;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma YetF {F} tail:@YetC F(YaLC tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&_&Body& ->).
set(entry:=set_var YaL8 v s)in*.
set(test:=If(Cmp Lower(YgT 192)YaL9)(Assign Local YaL8(YgT 192))panLang.Skip).
change(evaluate(Seq test(YaLB tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(YiI test eq_refl entry _ _ Test). }
pose proof(Ygj _(@YhD F)test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG:globals u=globals entry);exact Ev).
assert(ChU:Ya u(strlit "child")child).
{ unfold Ya;rewrite(Ybf(strlit "child")test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(YetE tail u last parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Test)C)Eu ChU Room Body)as(z&fin&End&Mlast&Cz&Ez&K&Gz&Gs&Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qb5b.
Module Q9E.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qam QaM Qa6 QlW.
Local Opaque evaluate.
Import QiN.
Import QZ.
Import Qa3 Qa9I QJ Qao Qaa QaP QaMi QPw Qb5a Qb5b.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YBX parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yo in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->Yiy(cells(YcNN child field handle count))(fun a=>~YBX parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yo by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yo by lia;lia.
Qed.
Theorem YetG {F}(s t:state 64 F)parent child logs tab ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->holds(YcNN child 88 logs 8)(memory s) ->holds(YcNN child 136 tab 24)(memory s) ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ (forall a,YBX parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(YbNR _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLI _ _ _ _ _ G Kid Sep Merge)as(Gl&_&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(YcY _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaLF _ _ _ _ 192 Parent Ch Add)as(ps&cs&_&_&_&Other).
destruct(Ybl _ _ _ _ Add)as(Lw&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:Ya w(strlit "child")child)by(unfold Ya;rewrite Lw;exact Ch).
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First)Code).
destruct(YetF YWi w t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Add)Cmid)Ew Kw Room Repay)as(u&last&Finish&End&Cu&Eu&Ku&LastG&EntryG&Keep).
assert(Prefix:forall a,YBX parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:YvP(fun a=>~YBX parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(YBX parent a));tauto. }
destruct(Y5k _ _ _ _ W(collection_below_parent child 88 logs 8 parent ltac:(lia)ltac:(lia)Gap Room)Logs)as(_&Ptr&Len).
destruct(Y5k _ _ _ _ W(collection_below_parent child 136 tab 24 parent ltac:(lia)ltac:(lia)Gap Room)Table)as(_&Src&Count).
destruct(YetB u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Q9E.
Module QQp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU QQ QT QN QS6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q9E Qi0 QaG Qao QaMi QaP Qaa QZ.
Definition YetH {F}(call:state 64 F)(parent:word 64):=exists child,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\ exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\ holds(YcNN child 88 logs 8)(memory call) /\holds(YcNN child 136 tab 24)(memory call).
Lemma YetI {F}(call z:state 64 F)parent rv:mapped call ->YE call parent ->YH parent ->YetH call parent ->evaluate(Yh guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->Yesp call z/\Yj z parent 216=Yj call parent 216.
Proof.
intros M Parent Fr(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table)Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(YetG call z parent child logs tab rv(proj1 M)Parent Ch ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;cbn in*;lia);cbn in*;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(YqX parent i a Fr);[cbn in I;lia|lia].
- apply(YqX parent 96 a Fr);lia.
Qed.
End QQp.
Module QkA.
Import Base.
Import words.
Import panSem.
Import Qao Qaa Qd3.
Open Scope N_scope.
Import Qa6.
Definition YetJ(child a:word 64):=exists i,List.In i[8;16;232] /\a=(child+n2w i)%w.
Lemma YetK child rec a:YH child ->w2n rec+104<=w2n child ->YetJ child a ->Ye3 child rec a/\w2n child<=w2n a.
Proof.
intros(_&Fit&_)Gap(i&I& ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(Ydy child i j ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq||reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QkA.
Module Qb5c.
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
Import QfA QayS Qa7 Qau QaDt QaK QeU QeL Qab QbJ QdZ QU QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaL QI0.
Lemma YetL {F}(s t:state 64 F)hp item index key value:let r:=table_arrays_at item in let tab:=Yq item in Ybj s hp item ->Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->evaluate(Yh guestFn_htab_item,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord value])),t) ->exists count leaf,Yao s tab 24 count/\w2n index<w2n count/\ memory s(YfO(array_order r)index)=Word leaf/\ key=(array_keys r+leaf*n2w(Qau.table_stride item))%w/\ memory s(YbZ(array_nodes r)leaf(n2w 8))=Word value/\ Yca(Yav item)(YV item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Ybkk _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeMZ _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(YeFw s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qau.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qb5c.
Module QMw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfA Qau Qa7 Qab QT QJ.
Open Scope N_scope.
Import QaL Qae Qar Qacg Qbk Qey Qa0 Qbh QaC.
Definition YjX {F}(en:state 64 F)bs tx msg owns(X:word 64->N->Prop):=forall hp old fresh warm,Yn en hp ->List.Forall2(YaU en bs)(block_rows++[YaJ])old ->List.Forall2(YaU en tx)tx_rows fresh ->List.Forall2(YaU en msg)message_access_rows warm ->Ydc en hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->exists b n,X b n/\YA b n a.
End QMw.
Module Qb5d.
Import QaC QpU.
Import Base Classical.
Import words.
Import panSem.
Import QaL Qbi QaQ Qa0 Qae Qbh QbA Qau Qar QMw Qey Qde Qbk.
Open Scope N_scope.
Definition YetM {F}(en:state 64 F)bs tx msg owns(P:list table_instance->Prop):=forall hp old fresh warm,Yn en hp ->List.Forall2(YaU en bs)(block_rows++[YaJ])old ->List.Forall2(YaU en tx)tx_rows fresh ->List.Forall2(YaU en msg)message_access_rows warm ->Ydc en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem YetN {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:YZ s bs tx msg fence first owns ->Yn s hp ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YetM s bs tx msg owns X -> (forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydc s hp owns((os++fs)++ws) ->forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->YetM t bs tx msg owns X.
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)H Grow Dom Byte Cov Frame.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:Ydc t stop owns((old++fresh)++warm)).
{ apply(Yls s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaU t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(YhR t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(YhR t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(YhR t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.
Theorem YetO {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:YZ s bs tx msg fence first owns ->Yn s hp ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YjX s bs tx msg owns X -> (forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydc s hp owns((os++fs)++ws) ->forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->YjX t bs tx msg owns X.
Proof.
apply(YetN s t bs tx msg fence first hp stop owns(fun group=>forall a,YiD bs tx msg group a ->exists b n,X b n/\YA b n a)).
Qed.
End Qb5d.
Module Q9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QZ Qfx QaG QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import Qer Qam Qcw Qkc QcF Qbs Qae Qad Q2i QQ3 QcK Q6K QUk Qj6 QbJ Qi0.
Import alignment.
Import Qb3P QVq Qey Qbi QaL Qa7 Q8p Qau QbY Qar Qad Qb5d Qbh Qbk Qa0.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YetP(s:state 64 F)(dst:word 64)(size:N):=w2n packet<=w2n dst/\(forall hp,Yn s hp ->w2n dst+size<=w2n hp) /\ Yem5 s bs tx msg owns dst size/\ Yem6 s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem YetQ(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YE s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybb(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybb(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YetP s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes -> (Yj t ev 144=Yj s ev 144/\Yj t ev 216=Yj s ev 216/\YetP t dst(w2n cap)) /\(YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original).
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ydef s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaD YF(Yh guestFn_set_retdata)s)as(k&Work).
destruct(Yddo s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)as(_&Keys&_&Keep).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(YqX ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(YAc s bs tx msg fence first hp owns Tables Ptr)as(old&fresh&warm&Block&Tx&Warm&Gr&Recover).
assert(KeepLookup:forall os fs warm,List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((os++fs)++warm) ->forall a,YiD bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YA in*;try lia;try(left;lia).
+destruct(proj1(proj1 G0 r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
+pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold YU in Far;destruct Far;[right|left];lia. }
assert(C:Yem6 t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(Yem7 s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)_ M Catalog Ptr Top(N.le_refl _)Tables Separated ltac:(lia)_(Keys _)(Keys _)Dom Byte Outside).
intros h parts records zones idx D Name Ready(Saved&Written&IX)Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i).
{ pose proof Fr as(Floor&Roof&_);change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?Yo in*by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+intros h H;unfold Yn in Top,H;rewrite Top in H;injection H as<-;exact Fit.
+split;[|exact C].
exact(YetN s t bs tx msg fence first hp hp owns(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YU dst(w2n cap)b len)Tables Ptr(N.le_refl _)Dom Byte Separated KeepLookup).
- split;[split|].
+apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+destruct C as(h&parts&records&zones&o&f&ix&End&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Registered&_) &IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem YetR(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YE s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybb(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybb(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YetP s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(YetQ s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Q9Z.
Module Qb5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qj6 QbJ.
Import alignment.
Import Qj2 Qcv Qa7 Qau QbW QbY Qar Qeh Q9Z Qb5d QkZ Qks Qie QayF QbM Qcy Qdr Qbi.
Theorem YetS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:mapped s ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M(Tables&Catalog)Owned[H Top Al Grow BG TG Dom Byte Older]End Accounts Index.
pose proof Tables as(h&os&fs&ws0&Ptr&A&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold Yn in Top,Hh;rewrite Top in Hh;injection Hh as<-;exact End.
- split.
+refine(YetN s t bs tx msg fence first hp top owns(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YU hp size b len)Tables H(proj1 Grow)Dom Byte _ _).
*intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
right;exact(proj2(proj2(YcF s hp _ _ _ _ Live Base Wide b len Seg))).
*intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r&b&len&I&Seg&C)]]];unfold YA in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&Limit);lia.
+pose proof Catalog as(h&parts0&records0&zones0&o&f&ix&Hh&D0&_&_&_&_&_&Name&_&_&Ready&_).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
assert(Rt:YaC t top ix).
{ refine(YeLh s t hp top ix Ready(proj1 Grow)Dom Byte _).
intros b len a Seg In;apply Older;pose proof(Ydn s hp ix b len Ready Seg);unfold YA in*;lia. }
refine(YeYc s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as<-.
assert(Pieces:forall b n0,YeE s hp dir parts records zones b n0 ->forall a,YA b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(YnP s hp dir parts records zones Dir b n0 Piece);unfold YA in*;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply Y5a|split]].
*exact(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Top(proj1 Grow)(or_introl eq_refl)Accounts Pieces).
*split.
-- intros b n0 a((q&length&Known&Lower&Upper) &Far)In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir)))q length Known);unfold YA in*;lia.
-- split;[exact Registered|split].
++intros b len Piece;left;exact(proj2(proj2(YnP s hp dir parts records zones Dir b len(YwD s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(Ya8 t top top r ix(YaQ _ _ _ R)(YaQ _ _ _ Rt));congruence).
subst r;left;exact(proj2(Ydn s hp ix b len Ready Seg)).
Qed.
End Qb5e.
Module Q9O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp QAx QSq Qazs QaP Qib Qag Qm4.
Local Opaque Yi guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:Yxe):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:Yh guestFn_rollback_child_access=Seq(YXr 168 264)(Seq(YXr 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition YetT f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qag.entry_ok k YetT)(functions guestAst) &&Qag.keeps_key k YetT(Yh guestFn_rollback_child_access)) [journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
    End Q9O.
Module Qb5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9u QAx QyY Qat Qao QcK QT QN QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qbs Qab.
Import Q9O.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End Reuse.
End Qb5f.
Module Qb5g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9u QAx QyY QaE Qat Qao QcK QT QN QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End Footprints.
End Qb5g.
Module Qb5h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9u QAx QyY QaE Qat Qao QcK QT QN QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qbs Qab.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End Footprints.
End Qb5h.
Module Qb5i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QAx QRT Q2i QQ3 QyY QaG QU QN QT QJ ProtectedGlobal QcK Qat Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5f Q9O QSq QaP Qib Q0s Q53 Qbv Q9u Qb5g Qb5h QCh QQp Qam.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:= |matched_access_case child rv:Ya s(strlit "child")child ->YJn(memory s)child 168 264 ->YJn(memory s)child 176 272 ->handled_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)) |empty_merge_case ev rv:YE s ev ->YH ev ->YetH s ev ->handled_child_return s(Yh guestFn_incorporate_child_on_success)(Some(panSem.Return rv)) |clear_retdata_case ev rv:YE s ev ->YH ev ->Ya s(strlit "n")(n2w 0) ->handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)) |grow_retdata_case ev len cap rv:YE s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybb(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)).
Import SiteTracker.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Let footprint(s:state 64 F):=YeZg s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:= |simple_child_case p r:handled_child_return s p r ->placed_child_return s p r|reuse_retdata_case ev len cap dst rv:YE s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybb(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybb(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 -> (forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->placed_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)) |truncate_child_case child rv:Ya s(strlit "child")child -> (exists bytes nodes order cap,let tab:=Y8(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\ Yiy(footprint s)(YcyK tab nodes order cap)) -> (forall u,evaluate(YXr 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=Y8(memory u)child 176 in @journal_region F tab bytes nodes order cap(memory u) /\Yiy(footprint s)(YcyK tab nodes order cap)) ->placed_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)).
End Finish.
End Qb5i.
Module Qb5j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QAx QRT Qb5V QcK Qab QT QN QJ Qat Qb5i Q9u Q2i FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End ChildArm.
End Qb5j.
Module Qb5k.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF QaF FrameIterationWork Qao Qcp Qbs QaC Qab.
Import QJ.
Open Scope N_scope.
Import Qfd QeR.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qat QyY Qer.
Import ProtectedGlobal.
Import Qb5Y QAx Qb5V Qbr Qa5 QaR QaI FrameIterationWork.
Definition YetU {F}(s:state 64 F):Prop:=exists op ev rec,eval s Yar=Some(ValWord op) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya6 s ev rec/\ ((exists fuel,Yxl YcP fuel op=true) \/95<=w2n op<=127).
Import Qb5j.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End DriverRollback.
End Qb5k.
Module Quv.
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
Import QJ Qab QT QN QU Qfx.
Open Scope N_scope.
Import Parameters.
Import QaZ FrameIterationWork QNM QgB QJ3 QdQ Qge Ql3.
Local Opaque Yi guestAst evaluate.
    Theorem YetV {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->exists ep,reached Ybq mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\ ((Ya fin(strlit "go")(n2w 0) /\evaluate(YoN,ep)=(None,fin)) \/ (eval ep YlE=Some(ValWord(n2w 0)) /\reached Ybq mid Yf8 ep/\evaluate(Yf8,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzZ YHO panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya1 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya1 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybq mid YHO mid).
{ change(reached(If YzZ YHO panLang.Skip)mid YHO mid).
eapply reached_child;[apply reached_root|exact(branch_run YzZ YHO panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybq mid(Seq epilogue_call YWy)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybq mid YWy ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YWy in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep YlE)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(YbMN ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run YlE YoN Yf8 ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Quv.
Module Qb5l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QAx QRT Qb5V QcK Qab QT QN QJ Qat Qb5i Q9u Q2i FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5j.
Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
  End ChildArmRoot.
End Qb5l.
Module Qb5m.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF QaF FrameIterationWork Qao QQ Qcp Qae Qbs Qab.
Import QJ.
Open Scope N_scope.
Import QKH Qfd QeR Qbm.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qm4 Qat QkO Qa2 Qer.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:forallb(fun k=>forallb(preserves_key k 7)Y5c)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import QarN Q0A ProtectedGlobal.
Import Qb5T Qb5U Qy9 Qb4i.
  Theorem YetW {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj7 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Yj7 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(Yer4 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=YaY s op).
intros z r Exec Good.
pose proof(Yesj en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold Yxl in Static;destruct(Yf6 op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Exec.
assert(Flow:YaZ r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction).
destruct(Yt1 p en z ev rec fuel r Static M Fr(YiC s en ev rec eq_refl Stack)Exec Flow)as(S&K&W);split;[|exact S].
apply(Yer3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After en z p r(YWL s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Exec); [|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.
Theorem YetX {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj7 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Yj7 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
apply(Yer4 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=YaY s(n2w b)).
intros z r Exec Good.
destruct(Ye0v b en z ev rec hp r Range eq_refl M Fr(YiC s en ev rec eq_refl Stack)H Max Exec Good)as(S&Keys&Words).
split;[|exact S].
pose proof(YbtM b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(Yf6 _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(YbP key(preserves_key key 8)(YbL key 8) (Q0A.push_leaf b)_ en z r(proj1 M)Exec).
cbn[Q0A.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(Yer2 s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qb5m.
Module Qb5n.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs QaC Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qat QyY Qer.
Import ProtectedGlobal.
Import Qb5Y QAx Qb5V Qbr Qa5 QaR QaI FrameIterationWork.
Import panLang.
Import QT QN Qfx QaI QJ Qa5 QaR Qab QaC.
Import Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QO2 QPC Qof Qsu Q8C QbJ Qcw.
Import FrameIterationWork Qer Qa5.
Import Qab Qj5 Qb5k Qb5l Qb5j.
Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End DriverRollbackReturn.
End Qb5n.
Module FlooredDriverReturn.
Import QaU Qbd Qwc Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF Q6K QaF FrameIterationWork Qao QQ Qcp QrL Q9M Q9N QQC QwR Q9Y Qad Qae Qbs QY Qaq QaC QZ Qab.
Import Qb4d Qb4f QG QJ Qac QaQ QjV QaL QbW.
Open Scope N_scope.
Import Qb4g QKH Qfd QfK QeR Qaa Qbm Qaj.
Import RegisteredStackPhrase Qap QaA QEH QfX QadL QdO QaF QcX QzU.
Import Qag.
Import Ast.
Import QN QT Qhj.
Local Opaque evaluate Yi dispatcher guestAst.
Import QRB Q7W QaE Qm4 QfK Qmd Qat Qds QyY QkO Qa2 QbD QcX Qer QZ QU Qaf.
Import Qb5T QarN Q0A ProtectedGlobal.
Import Qb5U Qb5Y Qb5W QAx Qb5V Qb5X QgB QdQ Qaz8 Qbr Qa5 QaR QbU QaI FrameIterationWork Qfr.
Import panLang.
Import QG QT QN QQ QbL QZ Qfx Qek QtW QaG Qcf QaI QJ Qaf QY QjJ Qa5 Qb8 Qap QaA QaR Qcc Qbn Qqh QJS Qab QaD Qaz Qak QU QaC.
Import QpR QaF QkO Qfd Qao Qaa Qac Qr8 QbU FrameIterationWork QjO QaB QL2 Qaj Qbd QeR.
Import Qcp QrL Q9M Q9N Qad Qae QfK QQC QwR Q9Y QEy QUx Qam QYL Qt8 Qb4O Qb4P QgD Qb4a Qb4Z Qnh QvS QCk QadZ Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qyt QaO QbH.
Import asm.
Import QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QPu QZ Q8C QbJ Qak Qcw Qam.
Import QcX QdJ FrameIterationWork QbU Qer Qa5 QnE Qbo QY.
Import QaA Qrh Qa9A Qab QaF Qap QfQ Qaj QNM QuV QgB Qj5 QaJ Qcl Qag Qaz Qge QaZ QbB Qbc QdQ QaB Qn6 Qb5k Qb5l Ql3 QL2 Qb9 QJ3 Qb5j Quv Qb5X Qb5T Qb5U Qy9 Qb4i Qj6 QId QoF Qke Qav Qfm Qcr QaS QLf Qbt Qco.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qq8 Qao.
Import Qaa QZ QaG Qll Qer QaI QaF FrameIterationWork QJ Qab QmE QaC.
Import Qdi Qbs QQ Qag ProtectedGlobal Qae Qad QY Qds QnH QfX QbL.
Import Qhj Qap QaA Qam Qe0 QlD QaU Qmn QmB QdO Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 Qac Qh9 Qfu Qaf.
Import QeR Qmd Qbm Qaj Ql2 QmR Qef QkO Qbf Ql1 Qul PlacedSites.
Import QwZ QuU QvE QgT Qs8 QcP Qa6 Qc2 Qbn QwV RunInvCont QvD.
Import QfH Qqn SiteEm QvM QvP QvT Qw7 QiP QiQ.
Import Qvo Qwb Qo0 Qu8 QvX QvF QiY QlT Qmw QoB QdX QvY.
Import Qro HandlerFam3 QvQ CoreSites2 QvA QvV Qpx Qug Qq7 Qn5 CoreSites3.
Import Quj Qhc Qbb QgP Qv7 Qas Qax Qbw QvK QcT QbE SiteTracker.
Import QvW Qrf Qqu Qvl Qjo QuG QjF Qu6 QeN Qqp QqW Qj9 Qws QvJ Qf7 QeT QaY Qwe QoA Qa1 QaD Qex Qvj Qnw QCg QCl QqR QHR QEp QbT QHL Qd4 Qc4 QbH QG Qdn Qcg Qfa QKX QGi QKw QKO QAf QdR QKR QLe QCS QBp QC4 Qhl Qdo QEk QfW Qgs Qb7 Qkb QGH QFN QF1 QGf QB9 Qx4 Qbc QwU Qyk QfF Qan QaV Qah QaJ QcB Qa8 Qyp Qbo Qvw Qw6 QbK Qcm QdK Qjs Qeg Qt3 Qd1 Qvr Qf6 QC3 QnG QcR QF4 QeZ QG9 Qai Qut Qk5 Qgq QdF Qgu QGS Qof QbG QGk Qf2 QfB QbN QhK QaL Qhm QAU QzW QF8 Qdl Qm2 QKz QIc QKG QuV Qaz QwE QCG QFY QiT QGN QG1 QKo QbJ Qep QdA Qfr QcE Qwa QrT QaO Qc1 Qsh QlR Qhg Qcc Qne Qea Qcl QDB QyW QB4 QwG QCb QGz Qpj Qvn QvB QDv QHB QGA QHX QgE QGM Qcq Qys.
Import QDU QCH QHC QJm Qkq QJM LowCells QJ5 QJ6 QJn QJu Qjq.
Import Qbv QIS QKj QIz QjL QDE QKt Qaw Qdt Qe6 QK7 QKY QKe QJ9 Qqk QoN QBZ QLd QLc Qc0 Qfq QbC Qck QcJ Qat Qay Qgf Qbl Qfn QkW QaW QhD QKk QHY QcQ Qxa QeJ Qie Qce Qbg Qbx QuJ QtZ QDF QEz Qwl Qte QGs QH2 QeW QvZ QvU Qeo Qeh Qdr Qju QfN QDu Qez QFV QjH Qxv QE0 QpQ QbA Qar Qj8 Qa0 Qbk QaT Qbh QFo QyL QFb Qau QaK Qct QK5 QhB Qf8 Qig Qh4 QaN QcA QgV Qby Qdk Qgj QgK QaX Qa4 QcS Qe2 Qca QeE Qd9 Qfl Qc5 QeM Qdp Qdh QcG Qgo Qff Qgh QgL Qec QgX Qdb QeS Qij Qhp Qic QhY Qhe Qis QgU Qit Qh1 Qiv Qio Qh5 Qiw Qil QhG QhJ Qfh QgJ QiB QiC Qip Qix QiI QiE QiF Qg7 Qgb QiJ QiD QcV Qia Qel QiL Qiy Qid QhV QhW Qbp Qcz QeA QiO QbX Qiu Qhw Qi3 Qb2 QiU Qev QhZ QiZ Qik Qi1 Qi4 QiR Qfs Qf3 QcD QiM QdT Qdz QeO Qgd QfG QeV QgY QaE QbM QdC Qd0 Qa7 QgQ Qi9 Qg0 Qho Qde QlI QgF Qci Qd6 Qg5 Qhu QlB QhN Qm0 QdV Qw3 QbB QK6 Qp8 QKu QyB Qhq.
Import panProps.
Import words alignment.
Import QK3 QLy QLN QLs QMB QNe QLW QMJ QFq QML QNf QMM QNq QnJ QNG Qx3 QMK QNd QNj Qnb QMv QMu QNc Qjm QjZ QhC Qbq Qk6 Qcj QLr Qes QpC QjM Qdd Qfz QaB Qnt Qgt Qlx QoH QjU Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qbu Qi2 QeC QhO QoK Ql4 Qqj QoY QaM Qgn QcZ Qo1 QaH Qsv Qsr QaZ QdB Qc8 QpA QmY Qi8 Qf1 Qrs Qrk Qpw QsK QsU Qt6 QsZ Qs4 Qs1 Qk7 QtK QrC QnC QfY Qs0 Qrg QkS Qoz Qqw QsE QqX Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd QlJ Qlq QoP QmK QmV QsY QBE Qsu QkP Qy8 QAP QfT Qa5 QBf QAr QBF QCt QCR QLD QLJ QBm QLU Qlm QLM QMk QNk Qkz QjJ QMR QNE Qj5 Qcf QdJ Qc7 Qhx QfQ Qdc QcW QnK Qa3 Qgm QhP Qph QqY Qre Qkl Qdx QnP QlM Qga QtS Qr9 QCM Qsa Qr3 Qtv QjD Qx5 Qwo Qyt QeP Qfv Qxh Qt2 QN5 QNZ QM6 QCm QCa QNr QNF Qrl QMl QLO QtD QNs QuT Qlh Qei QBH Qr0 QrD QN6 Qtb.
Import Parameters SourceSemantics.
Import option.
Import QMS QxJ QMe Qch QLj QK9 QKD QJT QDt QKV Qw4 Qrd Qba QIM QED QEh QK8 QcY QBx QMQ Qe3 QpB QA4 QkF QE6 QJK QMt QM1 Qxj QzG QAp QHy QLK Qe2 Qel QuT Qa8 Qlh Qtb QN7 Qj3 QhS Qms Qhi QmZ QnT QnU QkC QgH Qdg QdG Qem Qj0 Qhn QjW QiS Qgx QnR Qjc Qnm QnW Qft Qh8 QlP Qnk QnZ Qn0 Qnl Qf9 Qg9 QdZ QeL QoE QeU Qme QhR QkY Qnu Qou QmP Qk2 QmD QkE Qjj Qp2 Qr1 Qpi Qn8 QyK QnF Qyw Qmp QuO Qfw QDY QxC QGe QGq QGr QGx QF3 QF5 QOd QvG QAq QcV QAV QAe Qzu QxA QJf QOo.
Import QN0 Qtc Qqq QtR Qom QNH LinRel QGO QDZ QGt QHS LinDom.
Import QHm QJH QNt QOB QEg QAA QLl Qrl.
Import ZArith.
Import QAw Qgp Qym QIe QIf QEL QJg QKl QKP Qp6 Qyn QFL.
Import QdH Quk QyF QDC QMC QLF RmdEffect ShaEffect.
Import QOC QOp QMG Qtb QvG QAq QcV Qx3 QEX QIt QH8 Qrx QMz QNR QtB QEG QxT QIA QuK Qvb QIi QIB QNg QLa QM3 QIm QNS QM2 QNT QJa QOf QLT Qyv QKA QOe QCq QNY QNi QOD Qw8 QCz QOx QOE QMU QON QHq QOU Qy1 QOF.
Import QxJ Qj6 QqR Qj9 QcT SiteTracker Qex Qkq.
Import QdG Qse Qv6 QoR QpY Qem Qae QaK Qn4 Qej QeU QeL QZ Qeg Qt3 Qa2 Qav Qbz QdX.
Import Classical.
Import QJ Qaq QU QDQ Qad Qax QaY Qk1 Qd8 QbJ Qkz QeN Qw8 Qex QcT Qom.
Import Qcm QrD Qf7 QeT Qan QvH Qe0 Qjo Qqp QoA Qam Qhc Qbf QHr QOO Qbk QJ8 QI6 QDr Qb1 Qbv Qao Qn5 Qav Qbt QLG QN Qa9 Qbx QaE QN8 QDO QIv QN9 QHD QEa Qaz Qi5 QxZ Qwy Qbb QCA Qxm.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qch Qnr Qat Qha.
Import QRl QM5 QQY SiteTracker QaB QdM QOM QOA QO1 Qac QMT QAH.
Import QHu Qab Qau QaC QbS QcJ QbC Qbi QaQ Qcv QcI QPQ QN4 Qbl Qfw QaL QkQ QIU QKW QG3 QeB Qa8 Qag QEc QQo QAt QQ QaD QGh QQT QDD QLE QCj QqV QQw.
Import Qbh QaK Qfj QkU QJU QPg QJe QtC.
Import QQD QRN QbA QR8 QSn QPH QOn QDl QL8 QSy QL1 QR5 Qon QQU Qiq QrE QR6 QSz QLx Qaj QSc QoL QrK Qmk QaP QS9 QeE QaT Qc5 Qa0 QxC QTc QDz QOV Quw Qey QjZ QCy QRp Qm4 QSC QRB QSr QTn QUM Qaz9 QLV QIl QGE QFJ Qxr QdQ Qaz8 QTo QSp QRS QMA QjI QKv Qax8 QL3 Qar QwT Qaa Qbs QAx QyY Q7W Qb4h Qy9 Qb4i Qb5m Qb5n Quv.
Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  Theorem YetY root(start a b:state 64 F):mapped start ->reached root start Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->P a -> (forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->P ep ->evaluate(Yf8,ep)=(None,fin) ->P fin) -> (exists ep,mapped ep/\P ep/\evaluate(YoN,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(YetV a b Done Run)as(ep&_&Epi&Br).
pose proof(Yer6 a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop&RootRun)|(_&ArmSite&Arm)];[left;exists ep;exact(conj(YI _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.
  Theorem YetZ(s t:state 64 F)rv lower:mapped s ->P s -> (forall a b,reached driver s Yz a ->evaluate(Yz,a)=(None,b) -> ~YetU a ->P a ->P b) -> (forall a ep fin,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->P ep ->evaluate(Yf8,ep)=(None,fin) ->P fin) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->P t \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl y=Yl fin).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)by(intros x y E;exact(YWL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,Yl y=Yl x ->G x ->G y).
{ intros x y E[Px|(ep&fin&Me&Pe&Rr&Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(YdAZ P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(YbMV driver s x y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(YetY driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))as[(ep&Me&Pe&Rr)|Pf].
+split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(Ye8 _ On)as(w&Guard&Pos&_).
pose proof(Ycw x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)(YbMN ep fin Rr))as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=Ybg(YaX x)pc)in*.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(YetU a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
+exact(YetW a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo Before After La Check Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body).
+rewrite<-(n2w_w2n op)in Fetch.
exact(YetX a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec(w2n op)lo Before After La Range Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.
Module Qb5o.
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
Import Qaj Qab QT QN Qa7 Qau Qag QcK QCd Qf0 QfX QzL Qhj Qcc QbL Qee QQ Qaz QDp Qcf QaI Qao QJ QazJ Qbs Qwi.
Local Opaque Yi guestAst evaluate.
  Definition Yeta(key:mlstring):bool:=forallb(Qag.entry_ok key YeYE)(functions guestAst) &&Qag.keeps_key key YeYE Ynl.
Example start_key_checks:Yeta journal_key=true/\Yeta(strlit "journal")=true/\ Yeta(strlit "journal_cap")=true/\Yeta(strlit "bs")=true/\Yeta(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yetb {F}(s t:state 64 F)child rec ret key:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd4 child ->Yko s child ->Yeta key=true ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold Yeta in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8L s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8L s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall k,Qag.keeps_key k YeYE Ynl=true ->forallb(Qag.entry_ok k YeYE)(functions guestAst)=true ->FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(Yap _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb&Cb).
destruct(YK6 before last rec ret Cb Tail)as(Gl&_).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem Yetc {F}(x y:state 64 F)child rec key:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd4 child ->empty_word x ->Yko x child ->Yeta key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),Yap6 in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(Yetb en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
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
Import Ast.
Import Parameters.
Import QDu QaT Qat Qab QQ QN QT QJ Qa7 Qau Qao Qb5S Qb5Q QaC.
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
Import Qab QT QN Qa7 Qau QcK Qcc QbL Qee QQ Qcf QaI Qao QJ Q9V Qbs.
Local Opaque Yi guestAst evaluate.
Import Qb5Q QcK Qee Qj6 Qke QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal QbL.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT Qcc QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QMR QNE Qj5 Qcf Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qj6 Qkq Qeg.
Import QJ QbJ Qkz QeN Qom.
Import QvH QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qau QaC QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qbs Q9t Qb5o Qb5S Q9V Qb5Q.
  Lemma Yetd {F}(x:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:Yc7 x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->YGw x tx log address ->exists hp old fresh warm,Yesa x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z&J&C) &AF&LF&_&Slot&Leaf&Roots).
exact(Yesf x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia)Z J C Slot Leaf(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp)end)).
Qed.
  Lemma Yete {F}(x y head:state 64 F)child rec tx log address:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd4 child ->empty_word x ->Yko x child ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->YGw x tx log address ->YGw head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj&Cl&Cc&_&_).
pose proof(YecH x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm&_&_&Dom&_).
assert(Sy:YGw y tx log address).
{ apply(Yesi x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(Yetc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(Yetc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(Yetc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(Yesi y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal(@globals 64 F)Fr)).
- exact(f_equal(@memaddrs 64 F)Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Fr)).
Qed.
End Qb5p.
Module QoD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import Qy9 Q9t FlooredDriverReturn Qb5m Qb5k Ql3 QaE Qb4h Qb5p Qdi Q67 Qat.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition YhG(x:state 64 F):=Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition Yetf(x:state 64 F):=YhG x \/exists ep fin,mapped ep/\YhG ep/\evaluate(YoN,ep)=(None,fin) /\Yl x=Yl fin.
Lemma YyH(x y:state 64 F):Yl y=Yl x ->YhG x ->YhG y.
Proof. exact(YWL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma Yetg(x y:state 64 F):Yl y=Yl x ->Yetf x ->Yetf y.
Proof.
intros E[L|(ep&fin&M&P&Run&Same)];[left;exact(YyH x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma Yeth(head:state 64 F)owns:YaV head bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->sourceBase<=w2n bs ->YGw head tx log address ->YhG head.
Proof.
intros T Cover Low Seed.
pose proof(YBW head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yetd head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
exists nil;split;[|apply Yeqx].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma Yeti(a out:state 64 F):mapped a ->evaluate(Yz,a)=(None,out) ->YhG a -> (~YetU a ->YhG out) ->YhG out.
Proof.
intros M Body La Other.
destruct(classic(YetU a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
- exact(YetW a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite<-(n2w_w2n op)in Fetch.
exact(YetX a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec(w2n op)lo Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.
End BeaconLive.
End QoD.
Module Qb5q.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF QaF FrameIterationWork Qao QQ QwR Qae Qbs Qab.
Import QJ QaQ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qat Qer.
Import Qb4n QoD Qb4i QEy Qb5k.
Theorem Yetj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YZ s bs tx msg fence first owns ->Ycp s ->YhG bs pl rows n bo arr tx log buf address msg fence first lo s -> (~YetU s -> ~YeqW op ->YhG bs pl rows n bo arr tx log buf address msg fence first lo t) ->YhG bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call(hp&os&fs&ws&H&A&Max&_) (ev&rec&Fr&Small&Gap&Stack)Live Other.
apply(Yeti bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(YeqW op))as[Price|No];[|exact(Other Miss No)].
assert(Check:YTH(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(YTH(n2w(w2n op))=true);apply YerI.
destruct Tail as[Swap|[Data|[([|] &E)|([|] &E)]]];unfold YGu,YMk in*;lia. }
destruct(YGE s t ev rec hp op(or_introl Price)Fetch M Fr Small Gap Stack H Max Call)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
pose proof(YTN s t(w2w op)M Fetch Check Call)as J.
apply(Yer2 s t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qb5q.
Module Qb5r.
Import QaG Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF QaF FrameIterationWork Qao QQ Qcp Qbs Qab.
Import QJ QaQ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qat Qa2 Qer.
Import Qb4n QoD Qb4i Qb5k.
Import QgD Qb4Y QRJ QYL Qb4O Qb4P Qb5q.
  Lemma Yetk f cost:YsD f=Some cost ->forallb(fun k=>preserves_key k 7 f)Qb4n.rollback_counter_keys=true.
Proof.
unfold YsD;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.
Theorem Yetl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YZ s bs tx msg fence first owns ->Ycp s ->YhG bs pl rows n bo arr tx log buf address msg fence first lo s -> (~YetU s -> ~Ye5 s op ->YhG bs pl rows n bo arr tx log buf address msg fence first lo t) ->YhG bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(Yetj s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(Ye5 s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev&rec&Fr&Low&Gap&St).
apply(Yer4 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Before After s t(w2w op)ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other&Active&Short)].
- assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&message&flag&Static)].
- exact(Yeq5(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yepx(w2n op)(YaY s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)). }
split;[exact(YyH bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(Ya6(Yl z)ev rec);now rewrite Same.
- unfold YE in Active;rewrite(proj1 St)in Active;injection Active as<-.
set(en:=YaY s(w2w op))in*.
set(Q:=fun x:state 64 F=>YRY s x ev rec/\ forall k,List.In k Qb4n.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(YeqP ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good).
- intros x y E(C&K);split;[exact(Ye17 s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&K)Entry Body End;split.
+exact(YeqQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+intros k In;destruct Entry as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbL k 7 f(proj1(forallb_forall _ _)(Yetk f cost Price)k In)vs p ls rt L(set_locals ls(dec_clock x))y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack&Keys&Words) &Journal);split;[|exact Stack].
apply(Yer3 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Before After en z dispatcher r(YyH bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live)Run); [|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qb5r.
Module Qb5s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qaf QjJ Qa5 FrameIterationWork Qb8 Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao Qac Qr8 QbU FrameIterationWork QaB.
Import Parameters.
Import Qcp QrL Qad Qae Qb9 Qbr.
Definition Yetm {F}(s a b:state 64 F):=exists pre,driver_prefix s pre/\Yan Yaq pre=true/\Yl a=Yl(dec_clock pre) /\ clock b<=clock pre/\ clock a<=clock pre.
Theorem Yetn {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) -> (forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->Live s ->Result s -> (forall x y j,(exists pre,driver_prefix s pre/\Yan Yaq pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YF YR x=Some j ->lower<=clock y ->Live x ->Result y/\(Yan Yaq y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaD YF driver s)as(k&W).
destruct(Yahb s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s Yb7 u ->Result u ->(Yan Yaq u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YCk _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl)))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (YaxI s));[exact(Rf s(Yc8 s)eq_refl R0)|intros _;exact(Lf s(Yc8 s)eq_refl L0)].
Qed.
  Theorem Yeto {F}(s t:state 64 F)rv lower(G P R:state 64 F->Prop):let L:=fun u=>(G u/\Ycp u) /\P u in(forall x y,Yl y=Yl x ->P x ->P y) -> (forall x y,Yl y=Yl x ->R x ->R y) ->(forall x,P x ->R x) ->mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) -> (forall x,G x ->exists hp,Yn x hp/\w2n hp<=w2n Yy) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) -> (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->Yetm s a b ->L a ->(G b/\R b) /\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->P b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t/\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y)by(intros x y E(A&B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E((A&ev&rec&Fr&Low&Gap&Stack) &B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya6(Yl y)ev rec);now rewrite E]]]]. }
apply(Yetn L(fun x=>G x/\R x)s t rv lower Lf EndFrame Start(conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j(pre&Prefix&On0& ->)At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YbMV driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time(ex_intro _ pre(conj Prefix(conj On0(conj Frame(conj(N.le_trans _ _ _ ClockBound(N.le_sub_l _ _))MidClock))))) (Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+intro On;destruct(Ye8 _ On)as(w&Guard&Pos&_).
pose proof(Ycw(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybg(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Ye5 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga&ev&rec&Fr&Low&Gap&St) &_). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya6 out ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YGE a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qb5s.
Module Qb5t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ Qge QNM QgB Qn6 Ql3 QaZ FrameIterationWork QU Qbs Qat ProtectedGlobal Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yetp {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) -> (forall ep,evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid) ->eval mid YlE=Some(ValWord(n2w 1)) ->evaluate(Ybq,mid)=(None,fin) ->exists ep,Yl ep=Yl mid/\evaluate(YoN,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If YzZ YHO panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzZ=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya1 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya1 _ _ _ _ Rest)as(ep&Epi&Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep YlE=Some(ValWord(n2w 1)))by(change(eval(Yl ep)YlE=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YWy in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qb5t.
Module Qb5u.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbs QC7 Qdi QaC Qacg Qat QbW QQ.
Open Scope N_scope.
Import Qb50 Qb56 Qb57 Qb58 Qb59.
  Theorem Yetq {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->YaV t bs tx msg fence first owns/\ YoQ t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index IndexS.
split.
- exact(YIw s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yo9 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Yes6 s t hp top bs pl rows n bo arr tx log buf cell directory floor ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qb5u.
Module Qb5v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC Qdi Qha Qacg Qau QdC Qcy QcJ QbC Qa0 Qbh Qbk QaT Qat Qay QZ QU QN QT QJ QQ Qae Qct Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QavO Qb50 Qb51 Qb57 Qb58 Qb59.
  Theorem Yetr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->YoQ s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaJ]else tx_rows) ->Yj s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcJ key(record_key_size row)a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ YoQ t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yo9 s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yd1 s hp owns(old++fresh))by(eapply YcxM;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->Yd1 s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yau owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YqQ s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd36 s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd36 s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(Yeru s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
End Qb5v.
Module Qb5w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QavO Qat QaC Qdi Qau Qez Qqa QbA Qa0 QaT Qbk Qay QZ QU Qab QN QT QJ QQ Qct Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QI9 Qb50 Qb57 Qb58 Qb59 Qb5v.
  Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Definition query_owned(addr:word 64):=w2n addr+20<=dimword 64/\forall a,YcJ addr 20 a ->exists b len,owns b len/\YA b len a.
Definition YUW ceiling(s:state 64 F):=YaV s bs tx msg fence first owns/\ YoQ s bs pl rows count bo arr tx log buf cell directory floor ceiling.
Lemma Yets ceiling(s t:state 64 F):Yl t=Yl s ->YUW ceiling s ->YUW ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaV(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(Yert s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.
Theorem Yett ceiling(s t:state 64 F)addr:mapped s ->YUW ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yd5 8 "addr",s)=(None,t) ->YUW ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybo s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(Yets ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yq item))by(change(Yj(Yl ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yetr ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yq item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yets ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem Yetu ceiling(s t:state 64 F)addr ret:mapped s ->YUW ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YUW ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(Yets ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yq item))by(change(Yj(Yl ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yetr ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaJ(Yq item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yets ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qb5w.
Module Qb5x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qks Qeh Qdr QbW QT0 Qcy Qdi QaC Qat Qau QdC Qa7 Qar Qae QbA QaT QJ QQ.
Open Scope N_scope.
Import Qb4v Qb4w Qb50 Qb57 Qb58 Qb59.
  Theorem Yetv {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(packet protected:word64) (size bytes:N): (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YoQ s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->YoQ t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yn in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:Yd1 s hp owns(os++fs)).
{ apply(YcxM s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(YqQ s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(YhH _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:YoE s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:YoE s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(Ye9W s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeE s hp directory parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1(proj1 Reads)b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
destruct(proj1(proj2 Ix)hp old fresh Ptr Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(IndexReady:YaC t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2(proj1 Reads)item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:YaC t hp sitem).
{ pose proof SReady as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes sitem)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(Yp0 s t hp hp directory parts parts records zones Dir M Domain Byte Top(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(Yerc s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold Yn in H';unfold Yn in Top;rewrite Top in H';injection H' as<-;destruct(YqQ t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(Yern s t hp hp directory parts parts records zones(w2n fence)item sitem Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End Qb5x.
Module Qb5y.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbs Qdi QaC Qat QbW QQ.
Open Scope N_scope.
Import Qb50 Qb5u Qb5x.
Theorem Yetw {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YoQ s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->YaV t bs tx msg fence first owns/\ YoQ t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(Yetq s t hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first(w2n fence)owns).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdr QbW Qdi QaC Qat Qau Qa7 Qae QaT QJ QQ.
Open Scope N_scope.
Import Qb50 Qb5u Qb5x.
Theorem Yetx {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YoQ s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->YoQ t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(Yetv s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index Storage ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End Qb5y.
Module Qb5z.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qbi QaQ QBr QaL Qbh QaK QZ Qa7 Qau Qae Qks Qok QbW QQ.
Open Scope N_scope.
Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma Yety base specs rows:List.Forall2(YaU s base)specs rows ->List.Forall2(YaU t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold YaU,Yao,Yj in*;now rewrite Dom,Mem.
Qed.
Lemma Yetz hp r:YaC s hp r ->YaC t hp r.
Proof.
intros(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma Yeu0 hp owns rows:Ydc s hp owns rows ->Ydc t hp owns rows.
Proof.
intro Rows;apply(Yls s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.
Theorem Yeu1 bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s -> (forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YZ s bs tx msg fence first owns ->YFx s bs pl rows n bo arr tx log buf cell dir floor ceiling ->YZ t bs tx msg fence first owns/\YFx t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds) (hp&parts&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads).
assert(PtrKeep:forall p,Yn s p ->Yn t p).
{ intros p P;unfold Yn;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yety;assumption|apply Yeu0;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yety;assumption|apply Yeu0;assumption|apply Yetz;assumption|rewrite Index;assumption].
+refine(YeD3 s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready(Yetz _ _ Ready)).
intros;now rewrite Mem.
+refine(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte(PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl)_ _).
*apply Keys;right;right;right;left;reflexivity.
*intros;now rewrite Mem.
+intros r I Case;apply Yetz,Strong;[exact I|].
unfold Yj in Case|- *;now rewrite Mem in Case.
Qed.
End Preservation.
End Qb5z.
Module Qb60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ Qge Qn6 Ql3 FrameIterationWork QU Qbs Qat QbW ProtectedGlobal Qag Qab QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5t Qb5z QaQ QBr.
Theorem Yeu2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s ->YZ s bs tx msg fence first owns ->YFx s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Ya s(strlit "done")(n2w 1) -> (forall ep,evaluate(QdQ.epilogue_call,s)=(None,ep) ->Yl ep=Yl s) ->eval s YlE=Some(ValWord(n2w 1)) ->evaluate(Ybq,s)=(None,t) ->YZ t bs tx msg fence first owns/\YFx t bs pl rows n bo arr tx log buf cell dir floor ceiling/\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(Yetp s t Done Epi Kind Run)as(ep&Frame&Finish).
assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(YNJ _ _ Finish)(f_equal(@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoN=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(Yap k(fun _=>false)_(YoN,ep)(proj1 Me)K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(Yeu1 s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T&C).
exact(conj T(conj C Mem)).
Qed.
End Qb60.
Module QpW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavU Qat Qfx Qfp QaI Qab QN QT QJ Qavq Qn5 QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavy Qavz Qao Qaw0 QfD Qp8 Qaw5.
Import QawX QawY FrameIterationWork.
Import QEc Qge Qam.
Definition Yeu3 {F}(s:state 64 F):=eval s YlE=Some(ValWord(n2w 1)) /\(eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists saved,eval s(Ybb(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End QpW.
Module Qb61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qbs QQ ProtectedGlobal.
Import Qfd QfK Qac QeR Qbm Qaj QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import ProtectedGlobal.
Import Qb5w QbW Qat Qao.
Example stack_helpers_keep_storage_index:forallb(preserves_key(Yaf true)7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeu4 {F} stmt(s t:state 64 F)fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(Yaf true)=FLOOKUP(globals s)(Yaf true)).
assert(Frame:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(Yu9 stmt s P Frame _(YpQ stmt s P Frame YcP _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbL(Yaf true)7 f((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Prior).
Qed.
Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YUW bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
End PairedStack.
End Qb61.
Module Qb62.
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
Import QT QN Qaa QaH QaM QaZ QaD QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qaz QPy Qma QQ QN.
Definition Yeu5(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset -> (forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Yeu6 off e:off<72 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->Yeu5(panLang.Store(YcuF off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(YcuF off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[YcuF eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybl _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma Yeu7 g p q:Yeu5 p ->Yeu5 q ->Yeu5(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Yeu8 p q:Yeu5 p ->Yeu5 q ->Yeu5(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya1 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Lemma Yeu9:Yeu5 YcuK.
Proof.
apply Yeu7;[apply Yeu8|apply Yeu7].
- apply(Yeu6 56);[reflexivity|intros;eexists;reflexivity].
- apply(Yeu6 64);[reflexivity|intros;eexists;eassumption].
- apply(Yeu6 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YeuA {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off -> (forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaE YcuK(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(Yeu9 _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
Lemma YeuB {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(Yrv,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
change(memory z target=memory s target);refine(proj2(YeuA en z bs(n2w 1)target val B _ _ Body)).
- unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
End Qb62.
Module Qb63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qaa QaN QaX.
Import extra.
Import ProtectedGlobal.
Import QaVC.
Import SourceSemantics.
Import QgJ QaP.
Definition YeuC(pl arr:word 64)(n:N)(a:word 64):Prop:=a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n/\(a=(arr+n2w(16*j))%w \/a=Ypl arr j).
Definition YeuD(pl arr:word 64)(n:N) (m:Yxe):heap_assertion.
Proof.
refine {|cells:=YeuC pl arr n;holds:=fun h=>forall a,YeuC pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma YeuE pl arr(bs:word 64)n:w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->forall m,owned_below(YeuD pl arr n m)bs.
Proof.
intros P A B m a[->|[->|(j&J& [->| ->])]];unfold Ypl;rewrite Yo;pose proof(w2n_lt bs);lia.
Qed.
Lemma YeuF {F}(s t:state 64 F)pl arr n(bs:word 64):memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->YLp s pl bs ->holds(YeuD pl arr n(memory s))(memory t) ->memory t(pl+n2w 40)%w=Word(n2w n) /\YLp t pl bs.
Proof.
intros A N Bound(Room&rows&count&R&C&Small&After&Size&Values)Keep.
rewrite A in R;injection R as<-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,YeuC pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr&len&P&L&Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End Qb63.
Module Qb64.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QU QQ Qac QG QJ Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QoC QaP QaS Qaa QaN QaX QU Qa2 Qac.
Import extra.
Import ProtectedGlobal.
Import Qai QaVC.
Import SourceSemantics.
Import Qai QBf Qsu QaY7 QaP Qby QjB Qd9 Qma Qb62 Qdz Qc0.
Definition YeuG:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route YeuG(YLK[declaration_tail;declaration_tail]Ylu)YhP Yww.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeuH {F}(start s t:state 64 F)pl bs n lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YhP s ->follows_route YeuG YhP s Yww t ->lower<=clock t ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n pl ->YaK(w2n bs+72)(globals s) ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->memory s(pl+n2w 40)%w=Word(n2w n) ->YLp s pl bs ->Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\YLp t pl bs/\YaK(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front(hp&Ptr&Low&High)Pl Ntx Count Rows.
pose proof(YdG _ _ _ _ _ Path)as To.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&_& <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as<-.
assert(Fresh:evaluate(Qc0.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(Yrv,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(Ytq start s b lower M B Hit Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)Fresh)as(base&Hp&Ts&Stable&_&_&Keep).
unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as<-.
pose proof(YI _ _ _ _ Fresh(path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(YeuB b c bs a Mb(eq_trans Stable Block)ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Anc).
apply Keep;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(YbM _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->).
change(locals b=locals s);destruct(YbM _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity. }
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(Y0A s c pl bs bs Rows(N.le_refl _));exact Cells|].
destruct(YPm start s b M B Hit Fresh)as(base&stop&_&_&Ts' &End&_&Fit&_).
rewrite Ts in Ts';injection Ts' as<-.
exists stop;split;[|lia].
destruct(YbM _ _ _ _ _ Anc Logic.I)as(vs&body&ls&rt&rv&mid&_&Look&Run&_& ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qa2.YbL(strlit "heap_ptr")3(strlit "track_ancestor_access")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);exact End.
Qed.
End Qb64.
Module Qb65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qae QN QT QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qad QaN QaX.
Import extra.
Import ProtectedGlobal.
Import Qai.
Import SourceSemantics.
Import Qai QBf Qsu QaY7 QaP Qgs QdT Qdz.
Definition YeuI(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "lasth") |Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _)_))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access") |_=>false end.
Theorem YeuJ {F}(start t:state 64 F)lower site:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (site=Yoh \/site=YhP) ->reached QG.entry_call start site t ->lower<=clock t ->exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yn t hp/\w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros M B U P[->| ->]Site Cut;eapply(YdIK YeuI _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qb65.
Module Qb66.
Import Qan QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QoC QbE QaP QaS QaZ QaN Qaj QcY QaX QU Qac.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah QaVC.
Import SourceSemantics.
Import Qai QBf Qsu Qaw QaY7 QaP Qby Qdz Qgb Qb65 Qgs Qd2 Qb63 QAy QdT Qb2 QeO Qfq.
Definition YeuK {F}(s:state 64 F)pl bs n:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YaK(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\YLp s pl bs.
Definition YeuL {F}(start:state 64 F)lower:=forall call(s t:state 64 F)pl bs n arr, (call=YjN \/call=YgE) ->reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YG<=w2n pl ->Ybc start pl ->n<1073741824 ->YeuK s pl bs n ->memory s(pl+n2w 32)%w=Word arr ->owned_below(YeuD pl arr n(memory s))bs ->holds(YeuD pl arr n(memory s))(memory t).
Local Lemma YeuM {F}(start:state 64 F)lower call s t pl bs n:mapped start ->YeuL start lower ->(call=YjN \/call=YgE) ->reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YG<=w2n pl ->Ybc start pl ->n<1073741824 ->YeuK s pl bs n ->YaK(w2n bs+72)(globals t) ->YeuK t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block&Floor&Count&Rows).
pose proof Rows as(Room&arr&cnt&A&C&Small&After&Size&Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A(YeuE pl arr bs n Room After Size(memory s)))as Keep.
destruct(YeuF s t pl arr n bs A Count Bound Rows Keep)as(Ct&Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(Yap _ _(proj1 Qgb.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run);exact Block end.
Qed.
Definition YeuN:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route YeuN(YLK[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]Ylu)YaO YhP.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YeuO {F}(s:state 64 F)rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi&_&Gap&_&T);specialize(IH hi T);lia]. Qed.
Theorem YeuP input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YhP site ->YeuL start lower ->exists pl bs n,Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\w2n YG<=w2n pl/\n<1073741824/\YeuK site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(YdG _ _ _ _ _ Path)as To.
destruct(YnR input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)Visit)as(pl&bs&bo&n&Block&Nibble&Front&Pl&Ntx&Count&Small&Bo&Before&Fit&Rows&lo&buf&stop&Lo&Stop&_&End&_&Tables).
pose proof(YeuO s _ _ lo Tables)as Below.
assert(Layout:YeuK s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(YmY _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path)as PlT.
pose proof(YmY _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path)as NT.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(YjN,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(YgE,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached QG.entry_call start Yjo c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached Yoh a YhP t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached QG.entry_call start Yoh a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(Yay _ _ _ _ Rest);lia).
destruct(YeuJ start a lower Yoh M(Yab _ _ _ D)Prior Saved(or_introl eq_refl)Aroot Acut)as(ba&ha&B1&H1&L1).
destruct(YeuJ start t lower YhP M(Yab _ _ _ D)Prior Saved(or_intror eq_refl)Root Cut)as(bt&ht&B2&H2&L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yap _ _(proj1 block_output_name_checked)(YjN,s)(proj1 Ms)eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as<-.
rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)YaO _ _ _(proj1 Ms)eq_refl To)),Bo in B2;injection B2 as<-.
destruct(YeuM start lower YjN s a pl bs n M Calls(or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))First ltac:(pose proof(Yay _ _ _ _ Rest);lia)Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba&Fa&Ca&Ra).
assert(Test:evaluate(YCd,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit E1)E2))as Mb.
pose proof(Ygj _ YhD _(proj2(proj2 history_prefix_shape))b c _(proj1 Mb)Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:YeuK c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(Y0A a c pl bs bs Ra(N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(YbM _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,bs,n;split;[unfold Ya;rewrite PlT;exact Pl|split;[unfold Ya;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(YeuM start lower YgE c t pl bs n M Calls(or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold Ya;rewrite<-Loc,PlT;exact Pl|unfold Ya;rewrite<-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qb66.
Module QQK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaVC.
Import asm.
Import lemmas.
Import QaR QVQ.
Definition YzC {F}(s:state 64 F) :=exists arr n j pl(base:word 64),Ya s(strlit "ptxs")arr/\Ya s(strlit "i")(n2w j) /\j<n/\ Ycha s arr n pl/\Y7 s/\Yn s base/\w2n pl<=w2n base.
Definition YeuQ {F}(s:state 64 F)arr n pl:=Ycha s arr n pl/\exists hp,Yn s hp/\Y7 s/\w2n pl<=w2n hp/\w2n arr+16*n<=w2n hp.
End QQK.
Module Qb67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaTp Qdc.
Import asm.
Import lemmas.
Import QaR QoC QVQ Qnv QaX.
Definition YeuR:=Dec(strlit "ptxs")One(panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]Ylu YeuR(Seq Yen YfA).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YeuS {F} k sh e q(s u:state 64 F):child_run(Dec k sh e q)s q u ->exists v,eval s e=Some v/\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem YeuT {F}(start init:state 64 F):mapped start ->reached QG.entry_call start(Seq Yen YfA)init ->exists s,reached QG.entry_call start YeuR s/\memory init=memory s/\globals init=globals s/\ FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\ forall pl arr,Ya s(strlit "pl")pl ->Yj s pl 32=Word arr ->Ya init(strlit "ptxs")arr.
Proof.
intros M R;destruct(YeO _ _ _ _ _ _ transaction_pointer_path(proj1 M)R)as(s&At&p&mid& [= <-] &First&q&last& [= <-] &Second&_& <-).
destruct(YeuS _ _ _ _ s mid First)as(v&Read& ->).
destruct(YeuS _ _ _ _ _ last Second)as(i&_& ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(Ycfo s _ _ _ _ Addr Cell Read)as ->.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb67.
Module Qb68.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QG QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaN QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai QaVC.
Import SourceSemantics.
Import Qcj Qai QBf Qsu QaY7 QaP Qfq Qb67.
Definition YeuU(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma YeuV {F}(start t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeuR t ->lower<=clock t ->Y7 t.
Proof.
intros M B U P Visit Cut;eapply(Yld YeuU start t YeuR lower);try eassumption;try reflexivity.
Qed.
Definition YeuW {F}(start:state 64 F)arr n pl:=exists t(bs:word 64),reached QG.entry_call start YeuR t/\Ya t(strlit "pl")pl/\ Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr/\n<1073741824/\ w2n YG<=w2n pl/\w2n pl+136<=w2n bs/\w2n arr+16*n<=w2n bs/\YLp t pl bs.
End Qb68.
Module Qb69.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QQ QG QJ Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QbE QaP Qb7 Qec Qc8 QaD QaXQ QhV QaN QaX QU Q8I.
Import extra.
Import ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qb1w QaXQ Qaf Qb1s QgC.
Local Lemma YeuX input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yzg t ->Ya t(strlit "si")si ->Yh6 start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeO _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YJ _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y4N)Yox s Yzg t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y4N(YkW "execute_block")Yaul Yzg)by(exact(proj2(proj2 U))).
rewrite(YmY _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeO _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YIN,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(YehI input ctxt s0 k v si D At S).
Qed.
Theorem YeuY input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->Yh6 start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeO _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi5 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YehN input ctxt s0 k en lower D U P ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&_&Gap&Obj&_).
destruct(ProofBatch0075.Qb1w.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeO _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(YeuX input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhi _ _ _ V)as(w& ->);destruct(YMu en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qb69.
Module Qb6A.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import Qdt QbE QaP Qb7 QaN QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai.
Import SourceSemantics.
Import Qd2 Qaf QgC Qb68 Qb67 QcT Qby Qb1x Qb69.
Fixpoint preserved_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a&&preserved_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b|_,_=>false end.
Theorem YLO {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->preserved_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfB _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(YeJ _(_,_)Safe);[eassumption|left;reflexivity].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4s;exact Safe.
+destruct(YlU _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4s;exact Safe.
Qed.
Definition YeuZ:=spine_route YeuU Yas.
Local Example pointer_after_output:unique_route YeuZ YeuU Yas YeuR/\preserved_slot_route(strlit "pl")YeuZ Yas=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yeua input ctxt s0 k t pl lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeuR t ->lower<=clock t ->Ya t(strlit "pl")pl ->Yh6 start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeO _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
apply(YeuY input ctxt s0 k lower out pl D U P R);[pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia|].
unfold Ya in Pl|-*;rewrite<- (YLO _ _ _ _ _ _ _ Origin Slot(YJ _ _ C _ _ R)Path);exact Pl.
Qed.
Theorem Yeub input ctxt s0 k t pl lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeuR t ->lower<=clock t ->Ya t(strlit "pl")pl ->Ybc start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeO _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
destruct(YehO input ctxt s0 k out lower D U P ltac:(pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia)R)as(p0&_&_&_&_&Nibble&_&Bind&_).
unfold Ya in Pl,Bind;rewrite(YLO _ _ _ _ _ _ _ Origin Slot(YJ _ _ C _ _ R)Path),Bind in Pl;injection Pl as<-;exact Nibble.
Qed.
End Qb6A.
Module QAM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qb2 QQ Qah QJ QN QT Qac Qab QU Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QXx Qb69 QaX Qb7 Qby QPM QgC Qdt Qb6A.
Definition Yeuc:=spine_route YJz Yas.
Example beacon_payload_route:unique_route Yeuc YJz Yas YaO/\ preserved_slot_route(strlit "pl")Yeuc Yas=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YzT input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->Yh6 start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeO _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YLO _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YeuY input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QAM.
Module Qb6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qbs Qat QbW ProtectedGlobal Qag Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew Qag QaF FrameIterationWork QaI.
Local Example dispatch_keeps_storage_name:keeps_key(Yaf true)YhK Yz=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6B.
Module Qb6C.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qap QaA QbY QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab QUx Qam.
Local Abbreviation pop_body:=(Yh guestFn_stack_pop).
Definition Yeud:=Eval vm_compute in match block_bound YF pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound YF pop_body=Some Yeud.
Proof. reflexivity. Qed.
  Lemma Yeue {F} p(s t:state 64 F)r k:Yd8h p=true ->code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(p,s)=(r,t) ->source_work YF p s=Some k ->k<=1+Yeud.
Proof.
intros Check C Empty Run W;unfold Yd8h in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code Yi(strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as<-;change(1<=1+Yeud);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(Ya4c _ _ _ pop_work_limit_checked en)as(j&J&Bnd);apply YaDQ in J;rewrite J in W.
pose proof(Yd8g F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;injection W as<-;change(1+(j+0)<=1+Yeud);lia.
Qed.
End Qb6C.
Module Qb6D.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd Qap QaA QbY QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt8 QaU Qab QUx Qam Qb4P Qak.
Local Opaque evaluate dispatcher Yi.
Definition Yeuf(p:prog 64)(n:N):=forall F(s t:state 64 F)r k,code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(p,s)=(r,t) ->Yah r ->source_work YF p s=Some k ->k<=n.
Lemma Yeug f args tail ps b rt n:FLOOKUP Yi f=Some(ps,(b,rt)) ->Yd8f b ->Yeuf b n ->let call:=panLang.Call(Some(None,None))f args in Yeuf(Seq call tail)(1+YF call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite YaEV in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as<- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as<- <-;contradiction].
assert(Same:body=b)by(exact(Yak _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as<- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as<- <-.
fold call in W;rewrite(YaW YF call)in W;unfold call in W;cbn[work_layer]in W.
unfold Yhk in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(YaD YF b en)as(j&J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(YF call+(j+0)))=Some k)in W;injection W as<-;change(1+(YF call+(j+0))<=1+YF call+n);lia.
Qed.
Lemma Yeuh name sh e body n:Yeuf body n ->Yeuf(Dec name sh e body)(YF(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as<- <-;contradiction].
rewrite<-YaW in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in*end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as<- <-.
destruct(YaD YF body en)as(j&J);rewrite J in W;injection W as<-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.
Lemma Yeui {F}(s:state 64 F)k:code s=Yi ->source_work YF static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=Yh guestFn_require_not_static).
assert(L:lookup_code Yi(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply Yxk;vm_compute;reflexivity).
rewrite YaW in W;cbn[static_check work_layer]in W;unfold Yhk in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as<-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in*;destruct(evaluate(body,en))as[[o|]u];[destruct o|];destruct(Ya4c YF body 15 eq_refl en)as(j&J&Cap);apply YaDQ in J;rewrite J in W;injection W as<-;change(1+(j+0)<=16);lia.
Qed.
Lemma Yeuj tail n:Yeuf tail n ->Yeuf(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite YaEV in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(YaD YF static_check s)as(j&J);rewrite J in W;pose proof(Yeui s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as<-;change(1+j<=17+n);lia|].
destruct(Yeq1 s u None C E)as(Same&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(YaD YF tail u)as(h&H);rewrite H in W;injection W as<-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qb6D.
Module Qb6E.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd Qap QaA QbY QU QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import QaU Qab QUx Qam Qb4P Qb6C Qb6D.
Fixpoint rejection_phrase_quote(fuel:nat)(p:prog 64):option N:=if Yd8h p then Some(1+Yeud)else match fuel with O=>None|S d=>match p with|Dec _ _ _ tail=>option_map(N.add(YF p)) (rejection_phrase_quote d tail) |Seq(panLang.Call(Some(None,None))f args as call)tail=>if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then option_map(N.add 17)(rejection_phrase_quote d tail)else match FLOOKUP Yi f with Some(_,(b,_))=>option_map(N.add(1+YF call))(rejection_phrase_quote d b)|None=>None end|_=>None end end.
Local Opaque evaluate dispatcher Yi Yd8h.
Theorem Yeuk fuel:forall p price,rejection_phrase_quote fuel p=Some price ->Yd8f p/\Yeuf p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(Yd8h p)eqn:First.
1,3:intros[= <-];split;[exact(Yd8i p First)|intros F s t r k C Zero Run _ W;exact(Yeue p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B);split;[exact(Yepz _ _ _ _ R)|exact(Yeuh _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
- apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(Yeq2 _ R)|exact(Yeuj _ _ B)].
- destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(Yepy _ _ _ _ _ _ Fn R)|exact(Yeug _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition Yeul op:=match Yf6 op dispatcher with|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem Yeum {F} op(s t:state 64 F)r k quote:Yeul op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YF dispatcher s=Some k ->Yd8e r/\Yl t=Yl s/\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold Yeul in Check.
destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as<-.
destruct(Yeuk 4 leaf n Q)as(Reject&Budget).
destruct(Yly _ _ _ Route s Arg)as(_&Eq&Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(YaD YF leaf s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qb6E.
Module Qb6F.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd Qap QaA QbY QU QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import QaU Qab QUx Qam Qb6E.
Definition Yeun op:option N:=match Yf6 op dispatcher with|Some(route,Some(Raise ex e))=>Some(route+YF(Raise ex e))|_=>None end.
Definition Yeuo op:=match Yeun op with|Some n=>Some n|None=>Yeul op end.
Local Opaque evaluate dispatcher Yi.
Lemma Yeup {F} op(s t:state 64 F)r k quote:Yeun op=Some quote ->Ya s(strlit "op")op ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YF dispatcher s=Some k ->Yd8e r/\Yl t=Yl s/\k=quote.
Proof.
intros Check Arg Run Flow W;unfold Yeun in Check.
destruct(Yf6 op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as<-.
destruct(Yly _ _ _ R s Arg)as(_&Path&Grade);rewrite Path in Run;rewrite Grade in W.
rewrite YaW in W;cbn[work_layer YiW]in W;injection W as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool;injection Run as<- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem Yeuq {F} op(s t:state 64 F)r k quote:Yeuo op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YF dispatcher s=Some k ->Yd8e r/\Yl t=Yl s/\k<=quote.
Proof.
unfold Yeuo;destruct(Yeun op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as<-;destruct(Yeup op s t r k n D Arg Run Good W)as(No&Frame& ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(Yeum op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qb6F.
Module Qb6G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import asm.
Import panLang.
Import Qam Qa5 QcX Qap QaA QbU Qcn.
Import lemmas.
Import Qbc QbB QaB QbY.
Definition Yeur {F}(s:state 64 F):=exists pc size,eval s(Ybb(strlit "ev")0)=Some(ValWord pc) /\eval s(Ybb(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma Yeus {F}(s t:state 64 F)k:Yeur s ->evaluate(Ye2,s)=(None,t) ->source_work YF Ye2 s=Some k ->Ya t(strlit "done")(n2w 1) /\Yl t=Yl s/\(k=9 \/k=16 \/k=28).
Proof.
intros(pc&size&Pc&Size&Over)E W.
destruct(YahP _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)];[split;[apply YaT|auto]|].
destruct(YahP _ _ _ _ _ Next J)as[(-> & ->)|(h&More&H& ->)];[split;[apply YaT|auto]|].
destruct(YahQ _ _ _ _ _ _ _ More H)as(v&z&g&P&Sel&Work& -> & ->).
change(eval s(Ybb(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as<-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in*.
assert(Gr:eval en(Cmp NotLower(Var Local(strlit "pc"))(Ybb(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:Ya en(strlit "pc")pc)by apply YaT.
assert(B:eval en(Ybb(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _)Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite YaW in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(YcZ _ _ _ _ Sel)as(v& [= <-] & ->).
split;[apply Ycw;[discriminate|apply YaT]|split;[reflexivity|right;right;injection Work as<-;reflexivity]].
Qed.
Theorem Yeut {F}(s t:state 64 F)k:Yeur s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YbE s t k.
Proof.
intros Ex E W;destruct(YahQ _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YQv _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
assert(B:Yeur(YaX s))by(destruct Ex as(pc&size&P&S&Max);exists pc,size;auto).
destruct(Yeus(YaX s)mid j B Sel J)as(Done&Same&Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qb6G.
Module Qb6H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import asm.
Import panLang.
Import Qa5 Qb8.
Lemma Yeuu {F}(u fin:state 64 F)rest:Ya u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u/\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(Ye8 _ On)as(w&Guard&NZ&_).
cbn[Yaq eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction NZ;reflexivity.
Qed.
End Qb6H.
Module Qb6I.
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
Import QJ Qab QT QN QcE QU Q54 Qfx.
Open Scope N_scope.
Import Parameters.
Import Qm4 QBb.
Import lemmas.
Local Opaque evaluate Yi.
Import Qam Qap QaA QbY Ql3 QAz.
Lemma Yeuv {F}(s:state 64 F)w:Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->source_work YF Yd1p s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold Ya in A;rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change(source_work YF(Seq YGL(panLang.Return(Const(n2w 0))))s=Some 7).
assert(E:evaluate(YGL,s)=(None,s)).
{ unfold YGL;rewrite evaluate_eqn;cbn[evaluate_body];change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard;rewrite G;reflexivity. }
rewrite YaW;cbn[work_layer];rewrite E.
rewrite<-YaW.
assert(L:source_work YF YGL s=Some 4).
{ unfold YGL;rewrite YaW;cbn[work_layer];unfold QaR.Yan;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.
Import Qlg Qej QyR.
Lemma Yeuw {F}(s t:state 64 F)arg w k:code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->source_work YF(Call(Some(None,None))(strlit "state_restore")[arg])s=Some k ->k=YF(Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(YCQ _ _ _ _ _ E W)as(vs&p&ls&sh&rv&z&j&Args&L&Run&J&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd1p,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
erewrite(Yeuv _ w)in J;[now injection J as<-|reflexivity|exact Size].
Qed.
Lemma Yeux {F}(s t:state 64 F)w rv k:code s=Yi ->eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->source_work YF(Yh guestFn_frame_epilogue)s=Some k ->k<=22.
Proof.
intros C A Size E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaU p _ _ _ _ _(fun a b v H=>YiI p eq_refl a b _ H)E W)as(mid&g&h&Choose&G&End&H& ->)end.
rewrite YaW in H;injection H as<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite YaW in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
- destruct(YaD YF(Call(Some(None,None))(strlit "state_restore")[Ybb(strlit "cur_cont")24])s)as(j&J).
pose proof J as J';rewrite YaW in J';cbn[work_layer]in J';unfold Ybb,YfK in J';rewrite J' in G;injection G as<-.
assert(P:j=12)by exact(Yeuw s mid(Ybb(strlit "cur_cont")24)w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as<-;change(11<=22);lia.
Qed.
Import FrameIterationWork Qcn QfC Qbc Qa5 QbB QaZ.
Lemma Yeuy {F} (s t:state 64 F)w k:code s=Yi ->Ya s(strlit "done")(n2w 1) ->eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->evaluate(Ybq,s)=(None,t) ->source_work YF Ybq s=Some k ->k<=51/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapF _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YQv _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite YaW in A;injection A as<-.
destruct(YQv _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
pose proof(YdCO _ _ w C Snap Size Epi)as Data.
destruct(YCQ _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(Yeux(set_locals ls(dec_clock s))fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl start) (Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ybb(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(YapF _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YDm YF 0 YoN 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+g)+(7+h))))in K;lia.
- destruct(Ya1 _ _ _ _ Finish)as(x&_&More);destruct(Ya1 _ _ _ _ More)as(y&_&Put).
destruct(YcZ _ _ _ _ Put)as(v& [= <-] & ->);apply YaT.
Qed.
Lemma Yeuz {F} (s t:state 64 F)w k:code s=Yi ->eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbE s t k ->4+k<=86.
Proof.
intros C Snap Size Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Same;exact C).
assert(Sm:eval mid(Ybb(strlit "cur_cont")24)=Some(ValWord w))by(change(eval(Yl mid) (Ybb(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert(Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w))by(change(FLOOKUP(globals(Yl mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert(Rm:eval mid(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by(change(eval(Yl mid) (Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(Yeuy mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.
Import Qur Qge.
Theorem Yev0 {F}(s t:state 64 F)k:code s=Yi ->YdCQ s ->YbE s t k ->4+k<=86.
Proof.
intros C[K Cases]Step.
assert(R:eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold YlE in K;cbn[eval]in K.
destruct(eval s(Ybb(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as[Clean|(w&A&B)].
- pose proof(YapH s t k C Clean R Step);lia.
- exact(Yeuz s t w k C A B R Step).
Qed.
End Qb6I.
Module Qb6J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork QaB.
Import Parameters.
Import QJ3 QdQ QyR QqU Ql3 QaZ Qge Qer Qn6 Qam Qur Qcw Qkc QcF QjV Qbs Q6K Qb5t Qb6H QAX Qb6G Qcn QcX QaB Qb6I.
Definition YAT {F}(s:state 64 F):= (YaxE s \/Yeur s) /\YdCQ s.
Theorem Yev1 {F}(s t:state 64 F)k:mapped s ->YdCQ s -> (forall u j,evaluate(YR,dec_clock s)=(None,u) ->source_work YF YR(dec_clock s)=Some j ->YbE(dec_clock s)u j) ->frame_trace s t k ->k<=90/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\ evaluate(YoN,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Kind&Quiet)AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in*.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(Yev0 step u j(proj1 M)(conj Kind Quiet)Cleanup)as Price.
destruct Cleanup as(mid&last&h&Select&Done&Frame&Finish&_&Last&_).
change(Yl mid=Yl s)in Frame.
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ intros ep Epi;destruct Quiet as[Clean|(w&Snap&Count)].
- apply(YdC9 mid ep Cm);[change(eval(Yl mid)(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(YdCO mid ep w Cm);[change(eval(Yl mid)(Ybb(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|rewrite(f_equal(@globals _ _)Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid YlE=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x YlE)Frame)Kind)).
destruct(Yetp mid last Done Same Km Finish)as(ep&Ep&Root).
assert(Off:Ya u(strlit "go")(n2w 0)).
{ destruct(YdV _ _ _ _ _ _ Iter)as(v&after& [= <-] &Body& ->).
destruct(Ya1 _ _ _ _ Body)as(first&Take&Next).
change(evaluate(Ye2,YaX step)=(None,first))in Take;rewrite Select in Take;injection Take as<-.
change(evaluate(Ybq,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as<-.
apply Ycw;[discriminate|exact(YbMN ep last Root)]. }
destruct(Yeuu _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem Yev2 {F}(s t:state 64 F)k:mapped s ->YAT s ->frame_trace s t k ->k<=90/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\ evaluate(YoN,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Needs&Unmodified);apply Yev1;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in*.
destruct Needs as[[H|H]|Ex];[exact(YaxD step u j H Iter J)| |exact(Yeut step u j Ex Iter J)].
destruct(YaoS step u j H Iter J)as(mid&z&h&S&D&Eq&R&W&Last&Cost);exists mid,z,h;auto 10.
Qed.
Theorem Yev3 {F}(s t:state 64 F)rv k:mapped s ->YAT s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YF driver s=Some k ->k<=95/\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s/\ evaluate(YoN,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M Ready Run Work;destruct(Yahb s t rv k Run Work)as(fin&j&Trace&End& ->).
destruct(Yev2(set_var(strlit "go")(ValWord(n2w 1))s)fin j M Ready Trace)as(Bound& [Same|(ep&last&Eq&Root&Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.
Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yev4(s t:state 64 F)rv:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YAT s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(YaD YF driver s)as(k&Work).
destruct(proj2(Yev3 s t rv k M Ready Run Work))as[Same|(ep&fin&E&Root&Back)].
- split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
destruct(Yeqb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ep fin Me Owned Room Root(Ygs s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G&W).
split;[exact(Ygs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qb6J.
Module Qb6K.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qap QaA QbY QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6F FrameIterationWork Qcn QaF QbU QcX.
Definition Yev5(op:word 64):=option_map(fun j=>44+j+95) (Yeuo op).
Theorem Yev6 {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~YbE s t k -> (forall pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yeuo(w2w b)=Some price) ->YTX t/\exists pc(b:word 8)cap,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ Yev5(w2w b)=Some cap/\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(YaoT s t k C Run W)as[Clean|(pc&b&z&j&Pc&Fetch&J&Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price&Price).
set(en:=YaY(Ybg(YaX s)pc)(w2w b))in*.
destruct Either as[(rv&E&_)|(ex&h&E&Stopped&Handler&Cost)].
- exact(False_rect _(proj1(Yeuq _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(Yeuq _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold Yev5;now rewrite Price|lia]]]].
Qed.
Definition Yev7:=List.map(fun b=>Yev5(n2w(N.of_nat b))) (List.seq 0 256).
Definition Yev8:=List.fold_right(fun(q:option N)n=>match q with Some k=>N.max k n|None=>n end)0.
Definition Yev9:=Eval vm_compute in Yev8 Yev7.
Lemma YevA:Yev8 Yev7=Yev9.
Proof. vm_compute;reflexivity. Qed.
Lemma YevB qs k:List.In(Some k)qs ->k<=Yev8 qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros[E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem YevC(b:word 8)cap:Yev5(w2w b)=Some cap ->cap<=Yev9.
Proof.
intros Price;rewrite<-YevA;apply YevB.
unfold Yev7;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb6K.
Module Qb6L.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qap QaA QbY QU QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6F FrameIterationWork Qcn QaF QbU QfX Qhj.
Theorem YevD {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~YbE s t k -> (forall pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yeuo(w2w b)=Some price) ->exists en last rv err,Yl en=Yl s/\Ya en(strlit "err")err/\ evaluate(Ynl,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C Empty Run W Op Byte.
destruct(YlL s t k C Run W)as[Clean|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price&Price).
set(site:=Ybg(YaX s)pc)in*.
destruct(YgS site u _ j C Fetch Call Grade)as(z&g&J& [(rv&E&_)|(ex&h&E&Handler&H&_)]).
- exact(False_rect _(proj1(Yeuq _(YaY site(w2w b))z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(Yeuq _(YaY site(w2w b))z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u ex Cz eq_refl Handler)as(err&ls&v&rv&Id&Arg&Body&Finish).
exists(set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qb6L.
Module Qb6M.
Import Qb6L Qa2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qap QaA QbY QU QT QN Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6F FrameIterationWork Qcn QaF QbU Qhj Qf0 QbL QaG QDK Qur Qge QQ.
Theorem YevE {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~YbE s t k -> (forall pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yeuo(w2w b)=Some price) ->exists en last rv err,Yl en=Yl s/\Ya en(strlit "err")err/\ evaluate(Ynl,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof. exact(YevD s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)Ynl) [strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YevF {F}(s t:state 64 F)ev rec err rv w:mapped s ->empty_word s ->YE s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->YdCQ t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(YoS s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys&Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&H&_);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(Ybb(strlit "cur_cont")i)=eval s(Ybb(strlit "cur_cont")i)).
{ intros i B No;unfold Ybb;cbn[eval];rewrite(YdJ s _ _ _ Cur),(YdJ t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(YcMW ev rec rec i Gap Fit(or_introl eq_refl)B No))|];reflexivity. }
split;[unfold YlE;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qb6M.
Module Qb6N.
Import Qb6F Qhj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QbL Qfx QaG QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao QbU FrameIterationWork.
Import Parameters.
Import Ql3 Qge Qer Qam Qur Qcw Qkc QcF Qbs Qcn Qb6J Qb6M Qb6K QaG.
Definition YevG {F}(s:state 64 F):=forall pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yeuo(w2w b)=Some price.
Definition YBy {F}(s:state 64 F):=exists ev rec w,YE s ev/\YH ev/\scratchStart<=w2n rec/\empty_word s/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev/\ eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\ eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\ eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) /\YevG s.
Theorem YevH {F}(s t:state 64 F)rv k(P:state 64 F->Prop):mapped s ->YBy s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YF driver s=Some k -> (forall x y,Yl y=Yl x ->P x ->P y) -> (forall x y,mapped x ->evaluate(YoN,x)=(None,y) ->P x ->P y) -> (forall en last err val,Yl en=Yl s ->Ya en(strlit "err")err ->evaluate(Ynl,en)=(Some(panSem.Return val),last) ->P en ->P last) ->P s ->k<=99+Yev9/\P t.
Proof.
intros M(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Kind&Snap&Count&Empty&Byte)Run Work Frame Finish Handler Ps.
destruct(Yahb s t rv k Run Work)as(fin&j&Trace&End& ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Final:forall(a b:state 64 F),mapped a ->P a -> (Yl b=Yl a \/exists ep last,Yl ep=Yl a/\evaluate(YoN,ep)=(None,last) /\Yl b=Yl last) ->P b).
{ intros a b Ma Pa[Same|(ep&last&E&Root&Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(Yl ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+Yev9);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in*.
assert(Um:YdCQ head).
{ split;[unfold YlE;cbn[eval];change(eval head(Ybb(strlit "cur_cont")16))with(eval s(Ybb(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(YbE step u j))as[Cleanup|Non].
+assert(All:forall z n,evaluate(YR,dec_clock head)=(None,z) ->source_work YF YR(dec_clock head)=Some n ->YbE(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as<-;injection W as<-;exact Cleanup. }
destruct(Yev1 head fin _ M Um All(frames_stepped head u fin j rest On Iter J Tail))as(B&Ef).
split;[lia|exact(Frame fin t End(Final head fin M(Frame s head eq_refl Ps)Ef))].
+destruct(Yev6 step u j(proj1 M)Empty Iter J Non Byte)as(Stop&pc&b&cap&Pc&Fetch&Price&Cost).
destruct(YevE step u j(proj1 M)Empty Iter J Non Byte)as(en&last&val&err&Begin&Arg&Body&Last).
change(Yl en=Yl s)in Begin.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(YI _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Last;exact Ml).
assert(After:YdCQ last).
{ apply(YevF en last ev rec err val w Me);try assumption;match goal with|- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(Yl en));rewrite Begin;assumption end end. }
assert(Settled:YAT u)by(split;[left;right;exact Stop|change(YdCQ(Yl u));rewrite Last;exact After]).
destruct(Yev2 u fin rest Mu Settled Tail)as(Bound&Ef).
pose proof(YevC b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qb6N.
Module Qb6O.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs QaC Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Qb61 Qb5w QaC Qat.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaI.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YUW bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
End PairedDispatch.
End Qb6O.
Module Qb6P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QtL.
Import Qa3.
Import FrameIterationWork Qbs Qat QbW ProtectedGlobal Qag Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew Qag QaF FrameIterationWork QaI.
Local Example dispatch_keeps_storage_name:keeps_key(Yaf true)YhK Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb6B Qbv.
  Definition YevI {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(Y8(memory s)tx 40).
    Import Parameters.
  End Qb6P.
Module Qb6Q.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU QbX Qab Qau Qfq Qa7 Qbv QaL Qae Qad2 Qdg.
Lemma YevJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yej s(Y8(memory s)msg 152) ->Yej s(Y8(memory s)msg 160) ->exists other,YdAT s hp msg other.
Proof.
intros(h&old&fresh&warm&H&Al&Hi&Bs&Tx&Fence&Msg&Bound&BG&TG&Bl&Tr&W&G&ND&Owned)Heap EA EB.
unfold Yn in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yq a))in Sa;change(Yj s msg 160=Word(Yq b))in Sb.
unfold Y8 in EA,EB;unfold Yj in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qb6Q.
Module Qno.
Import QEw Qbs Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QgU QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import QbJ QdR Qbv.
Definition YbD {F}(s:state 64 F)msg:=w2n msg+176<=w2n(Y8(memory s)msg 152) /\w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160).
Lemma YevK input ctxt s0 k wrapper msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->YbD wrapper msg.
Proof.
intros D start W U P Time Name;destruct(YcxX input ctxt s0 k wrapper msg lower D W U P Time Name)as(a&b&hp& (_&A) & (_&B) &_&Low&Order&_).
unfold YbD,Y8;unfold Yj in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma YrU {F}(s t:state 64 F)msg:w2n msg+176<=dimword 64 ->(forall addr,YA msg 176 addr ->memory t addr=memory s addr) ->YbD s msg ->YbD t msg.
Proof.
intros Fit Keep;unfold YbD,Y8;rewrite !Keep by(unfold YA;rewrite Yo by lia;lia);trivial.
Qed.
End Qno.
Module QoT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX QVQ QaR Qab Qai QLP Qlj Qw9 QiG Qpb QS5 Qcb.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs(fun c=>c=ws)).
Definition Ygp(s:state 64 F):=mapped s/\ inv s/\ Yj s bo 24=Yj first bo 24/\ Ypz s bs bo arr.
Local Abbreviation guard:=Ygp.
Lemma YevL u v:Yl v=Yl u ->guard u ->guard v.
Proof.
intros E(Mu&Iu&Word&Rows);split.
- change(mapped(Yl v));rewrite E;exact Mu.
- split;[exact(YeY0 bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(Yj(Yl v)bo 24=Yj first bo 24)|change(Ypz(Yl v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem YevM en:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v) ->reached QG.entry_call start Yag en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(Yeel start lower guard YevL _ Body en M At Cut Seed).
intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(Yei7 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YeXy start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(Ye9x start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Loop.
End QoT.
Module Qb6R.
Import Qat.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qau Qa7 Qhl QT QJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qfq Qat Qau Qay.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YevN(bs bo:word 64)(b:word 64)(n:N):Prop:=b=YD bs/\n=w2n bo-w2n(YD bs).
        End Qb6R.
Module QH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb2 Qai5 QJ QN QT Qab Qai Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qgd QfG Qlj Qbh Qcy Qg2 Qau QaT QbM Qbk Qad.
Theorem YevO {F}(s:state 64 F)bs bo arr:sourceBase<=w2n bs ->Ysy s bs ->w2n(YD bs)<=w2n bo ->Ypz s bs bo arr.
Proof.
intros Low(Room&Key&Order)Before hp items Bind Ready.
destruct(YclN s bs(YD bs)(block_rows++[YaJ])(Yac bs(n2w 80))ltac:(lia)YclL Order)as(initial&Fields&Ordered).
assert(Eq:items=initial).
{ apply(Yvp s hp(YD bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(YclP s _ _ _ item Ordered I)as(stop&_&Max&R);exact(YclD s stop _ item R Max). }
subst items;apply(Yeh6 _ _ _ _ _ _ Ordered);now left.
Qed.
Theorem Y9d input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->sourceBase<=w2n bs/\Ysy first bs/\w2n(YD bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(YcxJ input ctxt s0 k sys lower D Sys Cut U P)as(b0&f0&header&out&a0&p0&rs&n0&owner&B0&_&Fm&_&J0&W&KeyEnd&Order&Initial&_).
assert(b0=b)by(exact(Yfl start b0 b(evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs&_&_&Rlo&Rend&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
destruct W as(_&Owner&_).
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as<-.
destruct J0 as(h0&key0&l0&head&tab0&_&_&_&_&_&_&_&_& (Name&_) &_).
change(FLOOKUP(globals(Yl f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(Yl first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as<-.
split;[lia|split;[|lia]].
change(Ysy(Yl first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.
Theorem YevP input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->Ypz first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(Y9d input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)as(Low&Initial&Bound);exact(YevO first bs bo arr Low Initial Bound).
Qed.
End QH3.
Module QwN.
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
Import QN QT QJ QQ QG Qdt QoC QqQ QbX QaX QaN Qaj QeA QcY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YevQ:=spine_route Ylu Ylm.
Example systems_loop_route:unique_route YevQ Ylu Ylm(Seq Yen YfA).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YK9 {F}(start initial:state 64 F):mapped start ->reached QG.entry_call start(Seq Yen YfA)initial ->exists first,reached QG.entry_call start Ylm first/\ follows_route YevQ Ylm first(Seq Yen YfA)initial.
Proof. intros M At;exact(YeO _ _ _ _ start initial systems_loop_route(proj1 M)At). Qed.
Import QeA QcY.
Definition YevR:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition YevS:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition YevT(p:prog 64):=match p with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YevU(p:prog 64):=match p with|panLang.Call(Some(None,None))f[]=>bool_decide(f=strlit "state_fresh_tx") |panLang.Call(Some(None,None))f[Const n]=>bool_decide(f=strlit "track_ancestor_access") &&bool_decide(n=n2w 1) |panLang.Call(Some(None,None))f[_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction") |_=>false end.
Lemma YevV p:YevU p=true ->p=YevR \/p=YevS \/YevT p=true.
Proof.
destruct p;try discriminate;unfold YevU;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate;intros Check;repeat match type of Check with _&&_=true=>apply andb_true_iff in Check as[Check Num]end;try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if Ylu p then true else match p with|Dec _ _ _ q=>loop_prefix_check q|Seq a b=>(Ymo no_reads a||YevU a) &&loop_prefix_check b|_=>false end.
Example system_effects_checked:spine_check YevQ Ylu Ylu Ylm=true/\loop_prefix_check Ylm=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YevW {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yx a=Yx b ->P a ->P b) -> (forall a u v,YevU a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Ylu target fin p s ->loop_prefix_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[symmetry;exact(Ygj _(@YhD F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End QwN.
Module Quo.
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
Import Qcb QqC QUI Qvt QqP Qma QbX Qae QU QQ QN QT QJ QeS Qev Qti Qdr Qab Qaz Qdz QeO QdT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qlj QqC Qpb Qg2 Qbk QbM Qbh Qcy Qau QdC QoQ Qar QaP.
Lemma YevX {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->YY7 s t hp bs ->YuI s bs property ->YuI t bs property.
Proof.
intros((_&PlLo&PlEnd&_) &_&Ix&_)H Dom Byte Keep Sep.
destruct Ix as(h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(YaU t bs)(block_rows++[YaJ])items).
{ eapply(ProofBatch0069.QqC.Ye9g s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:Yd1 t hp(YEf bs pl rows n log bo arr buf)items).
{ apply(YxZ s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros q b len a In S(Lo&Hi).
pose proof(Ydn s hp q b len(proj1(proj1 Group q In))S)as(Lower&End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len(or_introl(conj eq_refl eq_refl))S)as Apart.
unfold YU in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(Yvp t top hp bs _ xs items Slots BindT Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
Theorem YevY {F}(s t:state 64 F)bo arr pl rows n bs cell property:mapped s ->evaluate(Yrv,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YuI s bs property ->YuI t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YXK en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(YevX s(set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.
Theorem YevZ {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(Yrv,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->Ypz s bs bo arr ->Ypz t bs bo arr.
Proof. exact(YevY s t bo arr pl rows n bs cell(Yeh4 bo arr)). Qed.
End Quo.
Module QHv.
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
Import QN QT QJ QQ QG Qac QoC QqQ QbX QaX QaN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwN QKQ QaJ Qak Qk4.
Local Abbreviation loop_entry:=(Seq Yen YfA).
Local Example distinct_systems_to_loop:route_distinct YevQ Ylm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeva {F}(start u v:state 64 F):mapped start ->reached QG.entry_call start loop_entry u ->reached QG.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(YK9 start u M A)as(b&R&P).
destruct(YK9 start v M B)as(c&S&Q).
assert(E:b=c)by(exact(Yfl start b c(proj1 M)R S));subst c.
exact(Yecg _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M R))distinct_systems_to_loop P Q).
Qed.
Theorem Yevb {F}(start en init:state 64 F)lower:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en ->reached QG.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(YIB start en M At)as(i&head&j&ls&rv&ret&I&P&_).
rewrite<-(Yeva start i init M I R).
exact(N.le_trans _ _ _ T(Yay _ _ _ _ P)).
Qed.
End QHv.
Module QUc.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QoT Qmr Qb6R Qpb QLP Qcb Qar Qau QJ QG QQ Qai Qak QbX Qab QS5 QiG Qw9.
Open Scope N_scope.
Definition Yky {F}(s:state 64 F)bs bo:=YuI s bs(fun items=>forall row,List.In row items ->Yau(YevN bs bo)row).
Theorem Yevc {F}(start s t:state 64 F)lower bs pl rows n bo arr ws rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ym3 s ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs ws ->Yky s bs bo ->Yky t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(Ye9t start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(proj2(Yei3 s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.
Theorem Yevd {F}(start first en:state 64 F)lower bo arr pl rows n bs ws:let guard:=Ygp first bo arr pl rows n bs ws in let combined:=fun u=>guard u/\Yky u bs bo in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->combined init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->combined u ->combined v) ->reached QG.entry_call start Yag en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(Yeel start lower combined _ _ Body en M At Cut Init).
- intros u v E[G Gap];split;[exact(YevL _ _ _ _ _ _ _ _ u v E G)|].
change(Yky(Yl v)bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T[(Mu& [Out Cat] &Word&Receipt)Gap].
destruct(Yei7 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Receipt)as(E&End).
split;[|exact(Yevc start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Gap)].
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeXy start u v lower rv bo arr(n2w 0)M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Site Run Out).
+intros c C;exact(Ye9x start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
Import QH3 Qay Qgd Qg2 QT.
Lemma Yeve {F}(s:state 64 F)bs bo:sourceBase<=w2n bs ->Ysy s bs ->Yky s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(YevO s bs(YD bs)bo Low Init(N.le_refl _)hp items Bind Ready row In x k Seg)as Apart.
unfold YU,Ydk in*;lia.
Qed.
Import QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End QUc.
Module Q9F.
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
Import QT QN QJ QbX Qgs Qav QQ Qas Qcj Qai Qc4 Qb7 Qbg QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yevf(p:prog 64):=match p with DecCall _ _ f _(Seq Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "decode_transaction") &&bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:forallb(cut_entry Yig Yevf YvT)(functions guestAst)=true/\ Yft Yig Yevf YvT QG.entry_call=true/\ Yft Yig Yevf YvT YdM=false/\ forallb(YaG Yevf Qc4.writer_family)(functions guestAst)=true/\ excludes_site Yevf Qc4.writer_family YtA=true/\ forallb(YaG Yevf YP6)(functions guestAst)=true/\excludes_site Yevf YP6 Yqt=true/\ Yevf Yas=false/\Yevf(Seq Yqt YsF)=false/\Yevf YdM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yevg {F}(start s:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdM s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp/\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(YdIK Yevf YdM start s lower decoder_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:Y7 s).
{ eapply(Yld Yevf start s YdM lower);try eassumption;try reflexivity;try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End Q9F.
Module Qb6S.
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
Import QT QN QJ QDM QbX Qgs Qac QQ Qas Qai Qc4 Qaa Qak QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9F QoC QVQ QaW QUj QaR QaJ Qag Qba QIZ QVe QaX QbN Qahb.
Definition Yevh {F}(start:state 64 F)lower bo off limit:=forall initial head j finish en z rv,reached QG.entry_call start(Seq Yen YfA)initial ->earlier_transactions initial head j ->N.of_nat j<limit ->Yan tx_guard head=true ->evaluate(YdM,dec_clock head)=(None,finish) ->reached YdM(dec_clock head)Yag en ->Ya en(strlit "index")(n2w(N.of_nat j)) ->evaluate(Yag,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.
Theorem Yevi {F}(start initial head:state 64 F)j lower bo off limit:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevh start lower bo off limit ->reached QG.entry_call start(Seq Yen YfA)initial ->earlier_transactions initial head j ->FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached QG.entry_call start Yen initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Loop(Ycos _ _ _ Past))as Visit.
destruct(YbqX _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia)ltac:(lia))as(Bp&Old).
pose proof(Ycoq _ _ _ Past(Ycop _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(YdXN(dec_clock prior)finish(N.of_nat j) (proj1 Mi)Ix Run)as(d&dz&en&z&val&rv&DecodeAt&Decode&Min&Reach&Index&Men&Body&Out&_&Gin).
destruct(Yevg start(dec_clock prior)lower bo M B U P Iter ltac:(lia)Bp)as(hp&fp&sp&Ptr&Ord&Room).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite Gin;exact Ptr).
destruct(Ycpo d dz hp fp sp val(bo+n2w off)%w(path_mapped _ _ _ _ Mi DecodeAt)Pd Ord ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Input).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")YnT YdM=true)Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia)Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")YnT YdM=true)_ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem Yevj {F}(start en:state 64 F)lower bo off i:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevh start lower bo off i ->reached QG.entry_call start Yag en ->Ya en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->exists initial,reached QG.entry_call start(Seq Yen YfA)initial/\ reached(Seq Yen YfA)initial Yag en/\ (FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(Ycoj start en M Site)as(u&Dispatch&CallEdge&G&Mem&Dom&Index).
destruct(Ycod start u M Dispatch)as(iter&ls&rv&last&At&Inner&Call&Decode&G2&Mem2&Dom2&Iv).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(initial&j&Init&Past).
assert(Branch:reached YdM(dec_clock head)Yag en)by(eapply reached_child;eassumption).
pose proof(Yay _ _ _ _ Branch)as Time.
assert(Visit:reached QG.entry_call start Yen initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply reached_trans;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Ycos _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(Ycoq _ _ _ Past(Ycop _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:Ya en(strlit "index")(n2w(N.of_nat j)))by(unfold Ya;rewrite Index,Iv;exact Ordinal);unfold Ya in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(Ycor _ _ _ Past(proj2(path_mapped _ _ _ _ M Init)))as(_&Rank).
pose proof(Yaho initial)as R;assert(Yahn<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(Yevi start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh&Eh).
destruct(Yevg start(dec_clock head)lower bo M B U P At ltac:(lia)Bh)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ycpo(set_locals ls(dec_clock(dec_clock head)))last hp fp sp rv(bo+n2w off)%w Mi Ptr Ord ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End Qb6S.
Module QFd.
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
Import QT QN QJ QDM QbX QaA Qap Qaj Qgs Qac QQ Qas Qai Qc4 Qak QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9F.
Import SourceSemantics.
Import QoC QVQ QaJ QIZ QVe QaX QbN QT QN QJ QDM QbX QaA Qap Qaj Qgs Qac QQ Qas Qai Qc4 Qak QG Q9F QaR Qag QUj QY QaW.
Example environment_name_checked:forallb(Qag.entry_ok(strlit "be")YnT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yevk input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag en ->lower<=clock en ->exists iter,reached QG.entry_call start YdM iter/\reached YdM iter Yag en/\ FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\ forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(Ycoj start en M At)as(u&U&Edge&Ge&Me&_&_).
destruct(Ycod start u M U)as(iter&ls&rv&last&Iter&IU&Entry&Dec&Gu&Mu&_&_).
pose proof(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as IE.
pose proof(Yay _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(Yaj _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")YnT YdM=true)IE)).
- intros bo target Bo Small.
destruct(Yevg start iter lower bo M B Prior Saved Iter ltac:(lia)Bo)as(hp&fp&sp&Ptr&Ord&Room).
destruct Entry as(vs&Args&Look&Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(Ycpo _ last hp fp sp rv target Md Ptr Ord ltac:(lia)Dec)as(_&_&_&_&Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.
  Definition Yevl {F}(start:state 64 F)lower:=forall en z rv be,reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.
  Theorem Yevm input ctxt s0 k s t lower bo target work:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdM s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->evaluate(YdM,s)=(None,t) ->source_work YF YdM s=Some work ->exists entry z rv,reached YdM s Yag entry/\ evaluate(Yag,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target/\Yx t=Yx z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(Yevg start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yahi s t work(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(Ycpo d dz hp fp sp tx target Md Pd Ord ltac:(lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.
Lemma Yevn input ctxt s0 k initial head j lower bo be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevl start lower ->reached QG.entry_call start Yen initial ->earlier_transactions initial head j ->FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\ memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(reached_trans _ _ _ _ _ _ Loop(Ycos _ _ _ Past))as Visit.
destruct(YbqX _ _ _ _ Visit Guard Run)as(Iter&Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp&Ep&Old).
destruct(YaD YF YdM(dec_clock prior))as(w&Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(Yevm input ctxt s0 k(dec_clock prior)finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia)Bi Small Run Price)as(en&z&rv&Reach&Body&Input&Out).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(Yaj _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")YnT YdM=true)Reach));exact Ep. }
pose proof(Frame _ _ _ _(reached_trans _ _ _ _ _ _ Iter Reach)Body ltac:(lia)Ee)as Keep.
split;[|split].
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")YnT YdM=true)_ _ Run);exact Bp.
- rewrite(Yap _ _ environment_name_checked(_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")YnT YdM=true)_ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.
  Theorem Yevo input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevl start lower ->reached QG.entry_call start Yag en ->lower<=clock en ->exists initial,reached QG.entry_call start(Seq Yen YfA)initial/\ reached(Seq Yen YfA)initial Yag en/\ FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\ forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(Yevk input ctxt s0 k en lower D M B U P Site Cut)as(iter&At&Inner&Be&Words).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(initial&j&Init&Past).
pose proof(Yay _ _ _ _ Inner)as Time.
assert(Visit:reached QG.entry_call start Yen initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached(Seq Yen YfA)initial Yen head).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Ycos _ _ _ Past)]. }
assert(Whole:reached(Seq Yen YfA)initial Yag en).
{ eapply reached_trans;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(Yaj _ _ environment_name_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")YnT(Seq Yen YfA)=true)Whole)).
- intros bo be Bs Ee Small.
destruct(Yevn input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh&_&Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End QFd.
Module QKT.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qlj Qau Qa7 QZ QaP QaN QJ Qab Qw9 QiG.
Open Scope N_scope.
Import finite_map.
Import string.
Import mlstring.
Import Qpb.
Lemma Yevp {F}(s t:state 64 F)bs prop:memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->YuI s bs prop ->YuI t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom&Read) &Fields);split;[split|exact Fields].
+now rewrite<-D.
+unfold Yj in*;now rewrite<-Mem.
- intros r I;destruct(Ready r I)as(L&W&S&C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(Yf3 t s hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.
Lemma Yevq {F}(s t:state 64 F)bs bo arr:memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->Ypz s bs bo arr ->Ypz t bs bo arr.
Proof.
intros D B Mem R;exact(Yevp s t bs _ D B Mem R).
Qed.
End QKT.
Module Quu.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qpb Qar Qau QJ QbX Qab QiG Qlj Qay Qg2 QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import QUc Qlj Qg2 Qau Qa7 Qjj Qpb QJ Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yevr {F}(s:state 64 F)bs bo arr:w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 ->Ypz s bs(YD bs)arr ->Yky s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Ydk in*;lia.
Qed.
Lemma Yevs {F}(s:state 64 F)bs bo arr:w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 ->Ypz s bs(YD bs)arr ->Ypz s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YU,Ydk in*;lia.
Qed.
Lemma Yevt {F}(s:state 64 F)bs bo arr:w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 ->Yky s bs bo ->Ypz s bs bo arr ->Ypz s bs(YD bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_&_&St&_).
unfold YV,YIS,Yth in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Ydk in*;lia.
Qed.
  Theorem Yevu {F}(s t:state 64 F)bs bo arr:w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 -> (Ypz s bs(YD bs)arr ->Ypz t bs(YD bs)arr) ->Yky s bs bo ->Ypz s bs bo arr ->Yky t bs bo/\Ypz t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(Yevt s bs bo arr Lo Hi E R))as T.
exact(conj(Yevr t bs bo arr Lo Hi T)(Yevs t bs bo arr Lo Hi T)).
Qed.
  Lemma YqI {F}(u v:state 64 F)bs property:Yl v=Yl u ->YuI u bs property ->YuI v bs property.
Proof. intros E R;change(YuI(Yl v)bs property);rewrite E;exact R. Qed.
    Definition YeZ {F}(s:state 64 F)bs arr:=Ypz s bs(YD bs)arr.
  Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.
Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].
      End Quu.
Module Qb6T.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ QbX Qab QiG QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qbh Qbk QaT Qau QJ Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yevv spec:List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.
  Lemma Yevw {F}(s t:state 64 F)bs specs xs items: (forall spec,List.In spec specs ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->List.Forall2(YaU t bs)specs xs ->List.Forall2(YaU s bs)specs items ->forall q,List.In q xs ->exists i,List.In i items/\Yq i=Yq q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_&Gx) &_);destruct Ri as((_&Gi) &_).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j&Ij&E);exists j;split;[right;exact Ij|exact E].
Qed.
      End Qb6T.
