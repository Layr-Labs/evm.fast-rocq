From Candidate Require Import ProofBatch0047 ProofBatch0119 ProofBatch0085 ProofBatch0090 ProofBatch0104 ProofBatch0040 ProofBatch0075 ProofBatch0023 ProofBatch0034 ProofBatch0054 ProofBatch0001 ProofBatch0024 ProofBatch0000 ProofBatch0045 ProofBatch0051 ProofBatch0039 ProofBatch0012 ProofBatch0046 ProofBatch0007 ProofBatch0065 ProofBatch0125 ProofBatch0053 ProofBatch0011 ProofBatch0044 ProofBatch0068 ProofBatch0003 ProofBatch0073 ProofBatch0055 ProofBatch0022 ProofBatch0070 ProofBatch0041 ProofBatch0018 ProofBatch0106 ProofBatch0069 ProofBatch0120 ProofBatch0076 ProofBatch0006 ProofBatch0093 ProofBatch0020 ProofBatch0077 ProofBatch0002 ProofBatch0013 ProofBatch0049 ProofBatch0117 ProofBatch0014 ProofBatch0059 ProofBatch0124 ProofBatch0072 ProofBatch0083 ProofBatch0035 ProofBatch0095 ProofBatch0067 ProofBatch0061 ProofBatch0111 ProofBatch0052 ProofBatch0029 ProofBatch0032 ProofBatch0038 ProofBatch0114 ProofBatch0140 ProofBatch0074 ProofBatch0118 ProofBatch0036 ProofBatch0057 ProofBatch0139 ProofBatch0060 ProofBatch0025 ProofBatch0026 ProofBatch0028 ProofBatch0082 ProofBatch0005 ProofBatch0050 ProofBatch0056 ProofBatch0010 ProofBatch0021 ProofBatch0081 ProofBatch0137 ProofBatch0096 ProofBatch0080 ProofBatch0062 ProofBatch0132 ProofBatch0089 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0063 ProofBatch0092 ProofBatch0131 ProofBatch0127 ProofBatch0097 ProofBatch0129 ProofBatch0116 ProofBatch0133 ProofBatch0138 ProofBatch0134 ProofBatch0087 ProofBatch0091 ProofBatch0078 ProofBatch0135 ProofBatch0126 ProofBatch0037 ProofBatch0130 ProofBatch0115 ProofBatch0103 ProofBatch0058 ProofBatch0019 ProofBatch0105 ProofBatch0128 ProofBatch0123 ProofBatch0112 ProofBatch0079 ProofBatch0042 ProofBatch0004 ProofBatch0094 ProofBatch0084 ProofBatch0122 ProofBatch0121 ProofBatch0066 ProofBatch0100 ProofBatch0086 ProofBatch0136 ProofBatch0064 ProofBatch0109 ProofBatch0071 ProofBatch0043 ProofBatch0110 ProofBatch0107 ProofBatch0101 ProofBatch0099 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qcrk.
 
Import Base.
Import words.
Import Qas.
 
Class CachePin:Type:=cache_pin:word 64->table_instance->Prop.
End Qcrk.

Module Qcrl.
 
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
Import Parameters.
Import words.
Import SourceSemantics.
Import alignment.
Import QcH9 QcM QhF Qbn3 Qbd Qka Qah Qau Q1P Qan QIk Qcl Qaj QaM QaC QQ Qdv Qbb Qai Qaf Qc1 QJ Qcd Q3z QN Qaq Qas QG Qaz QdS QjY Qad QaW Qcj Qae QcL QEU Qar Qb1 Qwh Qcrk.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qdv.callees Qc1.fresh_tx_call).

Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.

Local Opaque evaluate guestAst Yi.

Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,Yo pre hp/\(cache_pin world item/\Ya9 start world) /\
YbU pre hp world item/\Ycd pre world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(YaR pre bs)(block_rows++[YaF])old/\
YdP pre hp(YnP world item)old.

Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
lower<=clock pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,(cache_pin world item/\Ya9 start world) /\
YbU m tx world item/\Ycd m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)m.
Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp&world&item&old&H& (Pin&Work) &Cache&Place&Gap&Bl&Group).
destruct(YtI start pre m lower M Base At U P Time Fresh)as(tx0&Ptr&T& (_&Dom&Byte&Words)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Active as(_&_&_&_&_&_&Bt&_&_&T0&_).
rewrite T in T0;injection T0 as<-.
destruct(YNr start pre m M Base At Fresh)as(addr&stop&Lo&Next&T1&Q&Al&Span&Tables).
rewrite T in T1;injection T1 as<-.
pose proof Work as(Low&_).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YkU pre hp world item Min Cache)as Fit.
pose proof(Yap _ _(proj1 YiLn)(Qc1.fresh_tx_call,pre)
(YP _ _(proj1 M)_ _ At)(proj2 YiLn)_ m Fresh)as Gl.
exists world,item;split;[exact(conj Pin Work)|split;[|split;[|split;[exact Gap|]]]].
- refine(Yis pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L&_&Top);unfold YB in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+intros h Hh b len R;destruct(Fit _ _ R)as(L&Size&Top).
unfold Yo in Hh;rewrite Q in Hh;injection Hh as<-;lia.
+intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))).
}
pose proof(YczQ pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_&_&Wtop).
destruct(YcnB m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh&Slots&Layout).
pose proof(YczK pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(YuE m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))).
}
assert(Ef:fs=fresh).
{ refine(YuE m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))).
}
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Pin.
End Qcrl.

Module Qcrm.
 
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
Import HostMemory.
Import QaA QgK QcM QhF Qbn3 Qch Qar Qaw1 Qka Qah QEH Q1P Qan Qbr QaC Q9A QaN QQ Qdv QEU QGJ Qmt Qn1 Qaf QJ QLh Qn7 QcRt QcW Qa7 QN Qaq Qas QG QNy Qaz Qad QE5 QcL QSY Qcrk.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Definition warm_cut:=before_mark Ym0 Yd9.

Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees warm_cut).

Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.

Local Opaque evaluate guestAst Yi.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,(cache_pin world item/\w2n YG<=w2n world) /\YbU e tx world item/\
Ycd e world bs/\
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)e.
End Pin.
End Qcrm.

Module Qcrn.
 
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
Import HostMemory.
Import SourceSemantics.
Import QcM QhF QY Qan QaC QEU Qbs QSY Qaq Qas Qaz Qad QcL QcRu Qcrk Qcrm.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:cache_pin world item ->
w2n YG<=w2n world ->YbU s tx world item ->
Ycd s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
Ycx bs pl rows n bo arr tx log buf regions s ->
(forall c k,YZ item c k ->w2n(YE bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Cache Placed Gap(Active&_&Apart)High.
exists world,item;refine(conj(conj Pin Low)(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(YkU s tx world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L&Size&End).
destruct Active as(top&_&_&Ptr&_&_&_&Bound&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L&_).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)].
}
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_&Away).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg].
}
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End Pin.
End Qcrn.

Module Qcro.
 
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
Import HostMemory.
Import SourceSemantics.
Import QcM QhF QY Qan QaC QEU Qbs QSY Qaq Qas Qaz Qad QcL QcRu Qol Qmt QcRv Qcrk Qcrm Qcrn.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
cache_pin world item ->w2n YG<=w2n world ->w2n bs<=w2n log ->
YbU s tx world item ->Ycd s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
Ycx bs pl rows n bo arr tx log buf(YiLk bs world item base)t ->
(forall b len a,YiLk bs world item base b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YB;lia|lia].
}
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Pin Low _ _ Gap Layout _).
- refine(Yis s t tx tx world item Cache(N.le_refl _)Name Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
+apply Older;unfold YB in Cell;lia.
+destruct(Gap b len Seg)as([Early|Late] &Sep&_).
*pose proof(YtL _ _ _ Ready _ _ Seg).
apply Older;unfold YB in Cell;lia.
*apply(Keep b len a);[right;right;auto|exact Cell|unfold YU in Sep;unfold YB in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Pin.
End Qcro.

Module Qcrp.
 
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
Import panLang.
Import extra.
Import QcM Qbn3 QbV Qez QT Qah QU Q1P Qan QdE QQ QcB Qdv QEU Q76 Q6x QTt QEY Qai Qmt Qaf QJ Qcd Qag QSY QcRv Qaa QN QG Qaz QcRw Qcrk Qcrm Qcro.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya9 start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj(conj Pin Low)(conj _(conj _(conj Gap _)))).
- refine(Yis s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+now rewrite Gl.
+intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=Yh guestFn_get_account.

Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees read_cut).

Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.

Local Opaque evaluate guestAst Yi.

Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out read_cut s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_&_&w&K&Bound).
pose proof Nib as AtNib.
rewrite(Ylf input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaH=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
set(regions:=YiLk bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b/\w2n YG<=w2n b).
{ pose proof Cache as(_&_&_&Room&Ready).
intros b len[B|[(-> &_)|(Seg&_)]];[specialize(High b len B);lia|lia|].
pose proof(YtL _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
pose proof(Yn _ _ _ _ _ _ Out Here)as At.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as Cs.
pose proof(Yap _ _(proj1 YiLm)(read_cut,s)Cs(proj2 YiLm)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P
(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Pin Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End Pin.
End Qcrp.

Module Qcrq.
 
Import QhF Qan QhQ.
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
Import Parameters.
Import QcJA QcH9 Qka QRY Qau QEH Qjd QcEU Qaj QaM QaN QQ Q46 QcEV QXf Qab Qai Qn1 Qc1 QJ Qaa QN QG QNy QcU Qad Qam Qbi Qu2 Qct QcJV QcRw QSY QcM Qol QcL Qmt Qcd QaC Qag Qb1 Qar Qaz QY QQK QEU Qaq Qas Qbh Q3z Qcrk Qcrp.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.

Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,(cache_pin world item/\Ya9 start world) /\
YbU m tx world item/\Ycd m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)m) ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->
lower<=clock p ->Yaw p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world&item& (Pin&Work) &Cache&Place&GapC&Layout).
destruct Index as(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap).
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
rewrite J' in Journal;injection Journal as<-;rewrite B' in Name;injection Name as<-.
pose proof Group' as(_&_&_&_&_&_&_&_&_&T' &_).
pose proof Group as(h&_&_&H&_&_&_&TxFit&_&T&_).
rewrite T' in T;injection T as<-.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words&Move).
pose proof Work as(Sponge&_& (digits&HpD&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in HpD,Hw;rewrite HpD in Hw;injection Hw as<-;exact Dig.
}
destruct(Yhxd input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl&Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0&_&_&H0&_&_&_&TxKey&_).
unfold Yo in H0;rewrite Hp in H0;injection H0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbD _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)).
}
pose proof Cache as(Bind& (_&Slot) &_&Room&Ready).
pose proof Place as(loCache&hiCache&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as<-;exact Work.
- exists world,item;split;[exact(conj Pin Sponge)|split;[|split;[|split]]].
+refine(Yis m p tx' tx' world item Cache(N.le_refl _)Gl Dom Byte _).
pose proof(YkU m tx' world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Sponge)Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_&_&Top).
destruct S as[(-> & ->)|Seg];unfold YB in W.
*apply Older;lia.
*pose proof(YtL _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+exists loCache,hiCache;split;[exact Min|].
apply(Yrg m p world bs loCache hiCache(Yx item)Forest Eq Room).
intros x L U0;apply Older;lia.
+intros b len Seg;destruct(GapC b len Seg)as(L&J&_&Sides);exact(conj L(conj J Sides)).
+destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia)ltac:(lia)
(Move _ Layout)C)as(_&_& (Active&Size&Apart) &_).
split;[exact Active|split].
*intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
*intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Pin.
End Qcrq.

Module Qcrr.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQE Qgd QcQF QbJ QbV QjP Qez QT QU QcEZ Qan Qbh Qaj QOd QaN QQ QEU Q6x Q28 QQK Qb2P QEY Qab Qai QJ QaV Qac QcRw Qfd Qaa QN Qb2R QG Qaz Qam Qbi Qu2 Qct.
Import panLang.
Import extra.
Import QcSA Qcrk Qcrp.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfe "sender").

Local Abbreviation check:= (Yh guestFn_check_transaction).

Local Abbreviation acct:= (Yh guestFn_get_account).

Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h s tx h ->
query_owned regions key ->Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Yaw s ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya next(strlit "sender")key/\YCS next tx key/\
Ycx bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next/\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.QcQF.Yen7 as(Prefix&Pure).
destruct(YgF _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjO _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6A _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemg input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite ProofBatch0124.QcQF.YeAS in Sub,Seen.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbh.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbh.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y8h en tx h).
{ apply(Yen3 s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty].
}
pose proof(Yhm1 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Yce seen en eq_refl).
exact(YG3 s seen Data(YbD _ _ _ _ Seen)
(Qbh.reached_byte_order _ _ _ _ Seen)Links).
}
destruct(YiIJ input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Yce mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(YbD _ _ _ _ Seen)(Qbh.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out(Yn _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc).
}
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Pin.
End Qcrr.

Module Qcrs.
 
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
Import panLang.
Import extra.
Import QgG QuC QbV Qez QnS QT Qah Q1P Q7F QQ Qdv QEU Q9w Qb2a Q28 QQK Qrr Qmt Qaf QJ QcRv QcRw Qaa QN Qaq QhQ QG Qaz Qad QcSB Qcrk Qcro Qcrp.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Definition suffix_cut:=Q9w.checked_account_tail.

Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees suffix_cut).

Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.

Local Opaque evaluate guestAst Yi.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=YiLk bs world item base).
set(saved:=YiLk bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YB b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->
Ycx bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(Yo0 input ctxt s0 k out _ u D Out Here)as(block&Name&Key).
destruct L as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yva input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_&Later)]];[contradiction| |];unfold YB in W;lia.
}
assert(Price:forall u v r,reached suffix_cut s YrA u ->
evaluate(YrA,u)=(Some(panSem.Return r),v) ->Ycx bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(YfLa input ctxt s0 k u v world r D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_&_&_&Room&Ready).
destruct R as[Bad|[(-> &_)|(Seg&_)]];[contradiction|unfold YB in W;lia|].
pose proof(YtL _ _ _ Ready _ _ Seg);unfold YB in W;lia.
}
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply QgG.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run
(conj(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active&Ext&Apart) &_&Keep).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yap _ _(proj1 YiMI)(suffix_cut,s)Cs(proj2 YiMI)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Pin Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End Pin.
End Qcrs.

Module Qcrt.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QcS0 QbV Qka Qez QT QU QEH Qan QaM QaN QEU Q9d Q28 QQK Qb2P QEY Qai Qaf QJ Qac QcSA QcRw QcSB Qaa QN QG QNy Qaz Qam Qct.
Import panLang.
Import extra.
Import QcSC Qcrk Qcrp Qcrr Qcrs.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfe "sender").

Local Abbreviation check:= (Yh guestFn_check_transaction).

Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path YeB Yd9 e YfP p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h p tx h ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->exists bound,child_run YfP p YsG bound/\caller_path YeB Yd9 e YsG bound/\

Yaw bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YO7 YeB Yd9 e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsG eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9d.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9d.YenX p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)).
}
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Yce p en eq_refl Links))
as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live&FirstCache).
pose proof Empty as(_&Htx&_).
destruct(YiLz input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[exact(Yce last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yl z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End Pin.
End Qcrt.

Module Qcru.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQE Qgd QcQF QbJ QbV Qka QRY Qez QY QT QU QcN QEH Qan Qbh Qaj QaM QaN QQ QEU Qb2c Q6x Q28 QQK Qb2d QSM Quw QEY Qab Qai QJ QcRw Qaa QN QG QNy Qaz Qam Qu2 Qct.
Import panLang.
Import extra.
Import QcSD Qcrk Qcrp.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfe "acct").

Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YsG p ->
caller_path YeB Yd9 e YsG p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->
exists bound,reached YsG p Ypd bound/\
caller_path YeB Yd9 e Ypd bound/\
Ya bound(strlit "sender")key/\Ycx bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->YhC tx storage p ->YhC tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb2d.shape_checks as(First&Pure&Slots&Shape).
destruct(Ywy mark YeB _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6A _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YO7 YeB Yd9 e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypd eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto].
}
rewrite(proj1 Ms)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEf input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YG3 p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIJ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce(Yce s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Yce z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:YhC tx storage en).
{ change(YhC tx storage s);unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty.
}
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End Pin.
End Qcru.

Module Qcrv.
 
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
Import panLang.
Import extra.
Import QVs Qch QbV Qez QY Qah QU QEH Q1P Qan Qbr Qaj Q7F QaC QdE QaN QQ QcB Qdv QEU Q28 QQK Qb2d QSM QTt QEY Qai Qmt Qaf QJ Qcd QSY QHL QcRv QcS8 Qaa QN Qaq QhQ QG Qaz Qad Qam QcS9 Qcrk Qcrm Qcro.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Definition edit_cut:=before_mark YeB Ypd.

Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees edit_cut).

Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.

Local Opaque evaluate guestAst Yi.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path YeB Yd9 e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YiME start lower ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
YhC tx storage s ->Yeg tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya9 start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf/\Yeg tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work(world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &nib&K&Nib).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=YiLk bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> &_)|(Seg&_)]];try lia.
pose proof(YtL _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price Site)))as Cs.
destruct(YiM6 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(Ylf input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcC start))YaH=Some(ValWord w))in W;rewrite K in W;
injection W as<-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(YfLa input ctxt s0 k u v world rv D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YB in InX;lia)
ltac:(lia)EndJ
ltac:(intros balance u v r R JU Arg((Active&Ext&Apart) &Su&Ru)Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len[[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)
as((Le&_) &Result&Keep).
split;[|exact Result].
destruct(YAx _ _ _ _ _ Path)as(last&Run&Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Pin Low ltac:(lia)Cache Place Gap
(YiMH s e Cs Path)_ _ Le Keep).
- rewrite<-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite<-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Pin.
End Qcrv.

Module Qcrw.
 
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
Import Parameters.
Import Qb1 QcS3 QcH9 Qgx QbV QeE Qar Qka Qah QU Qau QEH QcEU QaT Qaj QaM Qa9 Qbk QaN QQ Q8o QcEV Q28 QQK QcDz Qb2P Qrr Qai QcEb Qn1 Qaf Qc1 QJ QSY QHL QcS7 QcS9 QcS8 QcRw QcSC QcSD Qaa QN QbX7 QG Qam Qct QcSE Qcrk Qcrp Qcrt Qcru Qcrv.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->

Yaw p ->YiME start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf/\Yeg tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen6 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhm3 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound&Edge0&_&Links&PriceCache).
assert(E:bound0=bound)by exact(YiM1 p bound0 bound(YP _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupCache&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YP _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Bo.
}
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact Journal.
}
destruct(YWr start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Yva input ctxt s0 k out _ q bs scratch D Ro
(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(YiMD pre m q bs tx log PreCode Fresh
(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work&Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)
as(Result&Live).
exists tx,log,buf;split.
- destruct Result as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&_&Te&_) &_);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite<- (YiMH q e(YP _ _(YP _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End Pin.
End Qcrw.

Module Qcrx.
 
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
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QcH9 QcM QhF Qbd Qka QY Qnl Qau Qan Qaj QaM QQ Qtf Qbb Qrr Qai Qbs Qcd Qwh QN Qaq Qas QG Qad QcJH QcL QoG QT QbV Qcc Q2h QJ QeW Qcrk Qcrl.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.

Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas init ->reached Yas init p pre ->
YbP pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
(forall world item,Ya9 start world ->(exists hp,Yo pre hp/\YbU pre hp world item) ->cache_pin world item) ->YdV start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J Pins(hp&world&item&H&Work&Cache&Place&Gap).
pose proof(Pins world item Work(ex_intro _ hp(conj H Cache)))as Pin.
destruct Cat as((B&_) & (idx&Journal) &Indexed&top&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&Code&_).
destruct Journal as(_&key&log0&_&_&_&K&J0&_&_&Before&End&After&_).
rewrite J in J0;injection J0 as<-.
destruct Indexed as(hp0&log0&buf&old&r0&H0&J0&_&_&_&_&Bl&Group&_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Yva input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj(conj Pin Work)(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YU;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low&_).
pose proof(YkU pre hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YC2,Ybq;right;right;right;right;right;auto|exact Sg].
}
unfold YU in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.
End Pin.
End Qcrx.

Module Qcry.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf Qje QdV Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QOK Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah.

Import Q1Z.

Import Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import QOV Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt Q5K Q4X Qwh Qcf Q3z QcM QSY QQS QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT QCj QcrI QcFM QcET Qcj Qdc QEU QLh Qa7 Qee QlF QHL QS4 QHa Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import words alignment.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw QWP QcEJ Q8o Qah QeE Qa9 QNy Qb2L QcEB QbWn Qd0 QhQ QnS Qca QRY QU Qau Qaj Qbl QcH QaM Qdq Qrm QmK Qwt QEV Qou QY Qae QeD Qac QIM QUV QH8 QiK QRF QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QbO QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc QaB Qdb Qai QcEV QcEU Qb2d QbX7 QSM QcEF QcEt QcFM QcFJ QcE8 QcFN QcF6 QcF3 QpR Qb0 QmP QLK QPB Qc1 Qb2s Qay QcDz Qgx QaT Qax Qkd Qbk QcFP QcFQ QcFI QbX0 QcFO Qcf QcFL QgE Qlz QXf QPn QQK Qcj QcFR QcFd.

Import QcrK QcFu QcrL QcrM QcrJ.

Import QcH9 QcSV Qg6 QeW QRr QLh Q1M Qcd QcL QcM Qol QcST QcSP QQS Qtf QfM Qir.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example transaction_heap_mark:
forallb(YaG QYb.Yvf QcG.writer_family)(functions guestAst)=true/\
forallb(YaG QYb.Yvf Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem YjH0 input ctxt s0 k lower en site e bo arr pl rows n bs c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->reached Yal en YcS site ->
YD9 start site e lower ->
YbP en bo arr pl rows n bs c ->YdV start en bs arr ->YcG en bs ->
forall world item,YaC site world item ->YaC en world item.
Proof.
intros D start U P Root Hit((pr&md&PreAt&FreshS&_&ToSite&Te&_&Warming&KeepW) &pre&m&first&bs1&pl1&rows1&n1&bo1&arr1&ws&cells&Path)Cat Cache Link.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof Path as(RootP&Fresh&Route&Cut&Mf&Prior&Receipt&Encoded&Sponge&Ex&Cells& (Out&Cats) &Ptr&Gap).
pose proof Ex as(cell&InC).
assert(PreSite:reached Yal pr YcS site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact FreshS]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjGP start en pr site M Root PreAt Hit PreSite)as<-.
destruct Warming as((eh&top&Eh&Tsc&Span0) &WarmPath&DomW&ByteW&KeysW).
pose proof(cut_path_reaches _ _ _ _ _ Route)as ToE.
assert(PreAgain:reached Yal pre YcS site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(Yn _ _ _ _ _ _ ToE WarmPath). }
pose proof(YjGP start en pre site M Root RootP Hit PreAgain)as<-.
assert(FreshSame:m=md)by(rewrite Fresh in FreshS;now injection FreshS).
subst md.
pose proof(YaE _ _ _ _ ToE)as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tp.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock en)by lia.
pose proof(proj1(proj1(Cats cell InC)))as G.
pose proof(proj1(proj1 Cat))as G1.
rewrite G1 in G;injection G as<-.
assert(arr1=arr).
{ pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&_&_&_&_&_&_&_&_& (B1&_&_&F1) &_).
pose proof(proj1(proj2(Cats cell InC)))as(i2&h2&k2&l2&w2&t2&_&_&_&_&_&_&_&_& (B2&_&_&F2) &_).
rewrite B1 in B2;injection B2 as<-.
destruct(F1 56 arr(or_introl eq_refl))as(_&_&C1);destruct(F2 56 arr1(or_introl eq_refl))as(_&_&C2).
rewrite C1 in C2;now injection C2. }
subst arr1.
destruct(YR0 _ _ start en lower ProofBatch0120.QcJH.transaction_output_observer M Base U P Root Time)
as(other&init&BoEn&Init&Ptr0&To).
pose proof(Yhrx start en m e first lower bs pl1 rows1 n1 bo1 arr ws cells M Base U P Path Link)as LiveIndex.
destruct(YiMm input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells D U P Path LiveIndex)
as(p&Head&Tail&Tpr&Live).
pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&Hh&AlH&_&_&_&_&_&_& (_&_& (q&Hq&Rq) &_) &_).
assert(Low0:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(AlEn:forall hp,Yo en hp ->aligned 3 hp).
{ intros hp Hp.
destruct(YBN QYb.Yvf(proj1 transaction_heap_mark) (proj2 transaction_heap_mark)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
start en Yal M Base ltac:(vm_compute;reflexivity)Root)as(q1&Hq1&_&_&Al).
pose proof(eq_trans(eq_sym Hp)Hq1)as E;injection E as<-;exact Al. }
set(pin:=(fun w it=>YaC en w it):Qcrk.CachePin).
assert(Pinned:forall world item,Ya9 start world ->
(exists hp,Yo en hp/\YbU en hp world item) ->YaC en world item).
{ intros world item(Lw&_) (hp&Hp&Wc);exists hp.
split;[exact Hp|split;[exact(AlEn hp Hp)|split;[|split;[|exact Wc]]]].
- pose proof(eq_trans(eq_sym Hp)Hq)as E;injection E as<-;exact(proj2 Rq).
- exact(N.le_trans _ _ _ Low0 Lw). }
pose proof(@Qcrq.fresh_cache_price_at pin input ctxt s0 k e lower en m first bs pl1 rows1 n1 bo1 arr ws cells p D U P Path
(fun tx log buf J Name Active=>@Qcrl.prior_cache_allocate pin start en m lower bs pl1 rows1 n1 bo1 arr tx log buf M Base U P At Time Fresh
(@Qcrx.catalog_entry_prior pin input ctxt s0 k init _ en bs bo1 arr pl1 rows1 n1 cell log D Init To(Cats cell InC)J Pinned Cache)Active)
Head Tail Tpr Live)as Price.
destruct(@Qcrw.admission_to_environment_cache pin input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells p
D U P Path Head Tail Live(YiMe input ctxt s0 k lower D U P YiMk)Price)
as(tx&log&buf&Ts&J& (_&world&item& (LivePre&LowW) &CacheE&_&_&Lay) &_).
pose proof Lay as(Active&_).
pose proof Active as(he&os&fs&He&_&Lim&_&TxH&_).
pose proof(eq_trans(eq_sym He)Eh)as Eq0;injection Eq0 as<-.
assert(Me:mapped e)by exact(path_mapped _ _ _ _(YQ _ _ _ _ Fresh(path_mapped _ _ _ _ M At))ToE).
assert(World:FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))
by exact(proj2(Yak(strlit "ws")_(proj1 ws_pointer_after_init)QEH.Yd9 _ _ _(proj1 Me)
(ltac:(vm_compute;reflexivity):keeps_key(strlit "ws")Ydj QEH.Yd9=true)WarmPath)).
pose proof LivePre as(_&_&_&_&Lo&_).
assert(CacheS:YbU site top world item).
{ refine(Yis e site tx top world item CacheE ltac:(lia)World DomW ByteW _).
intros b len a Rg In;pose proof(YkU e tx world item Lo CacheE b len Rg)as(F1&F2&F3).
pose proof CacheE as(_&_&_&WT&Ready).
assert(Sp:w2n world<=w2n b).
{ destruct Rg as[(-> & ->)|Seg];[lia|pose proof(Yda e tx item b len Ready Seg);lia]. }
unfold YB in In;apply(KeepW he);[exact Eh|lia|lia]. }
intros w' item' (hs&Hs&_&_&_&Wc').
pose proof(eq_trans(eq_sym Tsc)Hs)as E;injection E as<-.
pose proof CacheS as(N1& (_&S1) &_&_&R1);pose proof Wc' as(N2& (_&S2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite S1 in S2;injection S2 as Addr.
pose proof(Ya7 site top top item item'(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)as<-.
exact LivePre.
Qed.
End Qcry.

Module Qcrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf Qje QdV Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QOK Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah.

Import Q1Z.

Import Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import QOV Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt Q5K Q4X Qwh Qcf Q3z QcM QSY QQS QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT QCj QcrI QcFM QcET Qcj Qdc QEU QLh Qa7 Qee QlF QHL QS4 QHa Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import words alignment.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw QWP QcEJ Q8o Qah QeE Qa9 QNy Qb2L QcEB QbWn Qd0 QhQ QnS Qca QRY QU Qau Qaj Qbl QcH QaM Qdq Qrm QmK Qwt QEV Qou QY Qae QeD Qac QIM QUV QH8 QiK QRF QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QbO QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc QaB Qdb Qai QcEV QcEU Qb2d QbX7 QSM QcEF QcEt QcFM QcFJ QcE8 QcFN QcF6 QcF3 QpR Qb0 QmP QLK QPB Qc1 Qb2s Qay QcDz Qgx QaT Qax Qkd Qbk QcFP QcFQ QcFI QbX0 QcFO Qcf QcFL QgE Qlz QXf QPn QQK Qcj QcFR QcFd.

Import QcrK QcFu QcrL QcrM QcrJ.

Import QcH9 QcSV Qg6 QeW QRr QLh Q1M Qcd QcL QcM Qol QcST QcSP QQS Qtf QfM Qir Qcry Qcrg QFM Qcrh QSb QvC Qcrj QCj Qzi QZg Qy2 Qcal Qoi QlG QwD Qrx QmL QIZ QfP QdV Qem QqK QbXA QbWY Qcre QCM QaY Qb5h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YjH1 input ctxt s0 k lower en bo env:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
w2n(env+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U Pv En Cut Bo Env.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YR0 _ _ start en lower ProofBatch0120.QcJH.transaction_output_observer M Base U Pv En Cut)
as(bo' &out0&BoEn&Out&_&Under).
destruct(YJu start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQg input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdO _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YW1 start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXh input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
pose proof(Yn _ _ _ _ _ _ ToInit ToEn)as ToEntry.
pose proof(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Ynq YkH=true)ToEntry))as E1.
pose proof(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Ynq YkH=true)ToEntry))as E2.
rewrite E1,BeB,Be in Env;injection Env as<-;rewrite E2,BoB in Bo;injection Bo as<-;exact Room.
Qed.

 
Theorem YjH2 input ctxt s0 k lower en b pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yal en.
Proof.
intros D start U P At Pl En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YJu start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQg input ctxt s0 k initial lower D M(Yae _ _ _ D)U P Init ltac:(lia))as(b1&Rb&Route&_).
change(reached QG.entry_call start YaV b1)in Rb.
pose proof(YfG start b b1(proj1 M)At Rb)as<-.
destruct beacon_payload_route as(Way&Slot).
destruct(YeF _ _ _ _ start b Way(proj1 M)At)as(out&Visit&Path).
pose proof(YMB _ _ _ _ _ _ _ Way Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
pose proof(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Path)(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Route)ToEn))as To.
exists out;split;[exact Visit|split;[pose proof(YaE _ _ _ _ To);lia|split;[unfold Ya in*;rewrite<-Keep;exact Pl|exact To]]].
Qed.

 
Lemma YjH3(start en:S) (bs arr pl w:word 64)q(a:word 64):
YdV start en bs arr ->YaC en w q ->w2n pl+64<=w2n w ->
(w2n a+8<=w2n pl+64 \/(w2n bs<=w2n a/\w2n a+8<=w2n arr+128) \/
(exists b len,YB b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\
forall c k,YZ q c k ->w2n arr+128<=w2n c ->YU b len c k) /\w2n bs<=w2n a) ->
forall c k,YZ q c k ->YU a 8 c k.
Proof.
intros(hp&w1&q1&Hp&_&Wc&_&Gap) (h&Hh&_&_&_&Wq)PlW Place c k Sg.
assert(h=hp)by(unfold Yo in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
assert(E:q1=q/\w1=w).
{ pose proof Wc as(N1& (_&A1) &_&_&R1);pose proof Wq as(N2& (_&A2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
split;[exact(Ya7 en hp hp q1 q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)|reflexivity]. }
destruct E as(-> & ->).
pose proof Wq as(_&_&_&Tab&Ready).
pose proof(proj1(Yda en hp q c k Ready Sg))as Lo.
destruct Place as[A|[(A&B)|((b&len& (I1&I2) &_&Out) &A)]].
- unfold YU;lia.
- destruct(Gap c k Sg)as[X|(X&_)];unfold YU;lia.
- destruct(Gap c k Sg)as[X|(X&_)];[unfold YU;lia|].
pose proof(Out c k Sg X);unfold YU in*;lia.
Qed.

 
Theorem YjH4(s:S)hp dir parts records zones index:
YcM s hp dir parts records zones ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->
Yh8 s(YcW(YhV s)) ->
forall b len,YjGf s dir parts(Ys1 s hp dir)zones index b len ->YhV s b len.
Proof.
intros Den Nm Ready Seed b len(h&H&Pc).
pose proof(proj1 Den)as H0;pose proof(proj1(proj2 Den))as Name.
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h.
destruct(Seed hp dir H Name)as(h&ps&rs&zs&Alt&Read&Idx&_).
pose proof(proj1 Alt)as H1.
assert(h=hp)by(unfold Yo in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sg];[exact(proj2(Read _ _(YGL _ _ _ _ _ _ _ _ _ _ Alt Pc)))|exact(proj2(Idx index Nm Ready _ _ Sg))].
Qed.

 
Theorem YjH5 input ctxt s0 k lower en site e env fee hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs(X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yal en) ->
reached QG.entry_call start Yal en ->reached Yal en YcS site ->lower+1<=clock site ->
YD9 start site e(lower+1) ->YcG en bs ->
YJk start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->Yo en hp ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->w2n bs<=w2n(env+n2w 32)%w ->
(forall b len,X b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n hp/\YhV en b len) ->
forall a,Y3e pl bo raw stable(fun p v=>fee_kept env fee p v \/(exists b len,X b len/\YB b len p) /\v=memory site p)a ->
YjGq site a.
Proof.
intros D start U P(out&Out&Tout&Pl&Under)At Hit Ts Admit Link Ready Hp PlBs BsBo BoArr Bo Env EnvLow Xout a Wa world q LvS c0 k0 Sg.
pose proof Ready as(Cache&h&_&Vat&_).
pose proof(proj1 Vat)as Hh.
assert(h=hp)by(unfold Yo in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
pose proof(proj1(proj2 Vat))as Cat.
assert(U1:YD QG.entry_call start(lower+1))by(intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag s sc fr A T;exact(P tag s sc fr A ltac:(lia))).
pose proof(YjH0 input ctxt s0 k(lower+1)en site e bo arr pl rows n bs c D U1 P1 At Hit Admit Cat Cache Link world q LvS)as Lv.
pose proof(YigY input ctxt s0 k lower out pl Yal en world q D U P Out Tout Pl Under Lv)as PlW.
assert(Ten:lower<=clock en)by(pose proof(YaE _ _ _ _ Hit);lia).
pose proof(YjH1 input ctxt s0 k lower en bo env D U P At Ten Bo Env)as EnvHi.
refine(YjH3 start en bs arr pl world q a Cache Lv PlW _ c0 k0 Sg).
pose proof Vat as(_&_&_&_&_&_&_&_& (VLow&_) &Clear).
pose proof Lv as(h&Hl&_&_&_&Wc).
assert(h=hp)by(unfold Yo in Hl,Hp;rewrite Hl in Hp;now injection Hp);subst h.
pose proof(w2n_lt arr)as Aarr;pose proof(w2n_lt bs)as Abs.
assert(BoCase:forall off,off<=72 ->a=(bo+n2w off)%w ->w2n bs<=w2n a/\w2n a+8<=w2n arr+128)
by(intros off O ->;rewrite Yq by lia;lia).
assert(PlCase:forall off,off<=56 ->a=(pl+n2w off)%w ->w2n a+8<=w2n pl+64)
by(intros off O ->;rewrite Yq by lia;lia).
pose proof(fun b len=>YjDt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len Vat)as Fit.
assert(Head:forall l,YiA raw rdata rcap stable sdata scap l 24 ->header_word l a ->
(exists b len,YB b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\
forall c1 k1,YZ q c1 k1 ->w2n arr+128<=w2n c1 ->YU b len c1 k1) /\w2n bs<=w2n a).
{ intros l In(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In);pose proof(w2n_lt hp).
assert(B:off<=16)by lia.
assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yq;lia).
split;[|rewrite E;lia].
exists l,24;split;[unfold YB;rewrite E;lia|split;[left;lia|]].
intros c1 k1 S1 Hi;exact(Clear world q Wc c1 k1 S1 Hi l 24 In). }
destruct Wa as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[E|[E|[E|[E|[]]]]];symmetry in E;[left;exact(PlCase 48 ltac:(lia)E)|left;exact(PlCase 56 ltac:(lia)E)|
right;left;exact(BoCase 56 ltac:(lia)E)|right;left;exact(BoCase 64 ltac:(lia)E)].
- right;left;exact(BoCase 32 ltac:(lia)E).
- right;left;exact(BoCase 40 ltac:(lia)E).
- right;left;exact(BoCase 72 ltac:(lia)E).
- right;right;exact(Head raw ltac:(left;auto)E).
- right;right;exact(Head stable ltac:(right;right;left;auto)E).
- destruct E as[(-> &_)|((b&len&In&Wi) &_)].
+right;left;lia.
+destruct(Xout b len In)as(X1&X2&X3);right;right;split.
*exists b,len;split;[exact Wi|split;[left;lia|intros c1 k1 S1 _;exact(X3 world q Lv c1 k1 S1)]].
*unfold YB in Wi;lia.
Qed.
End Qcrz.

Module Qcs0.
Import QlG Q8v QzO QH7 Qq8.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcM Qbld Ql3 Qax QaX Qbe Qcs QbN QcG QcO QbB Qa4 QaL Qft QfO Qao QJ QcTl QpL QaS Qfc Qaa QN Qab QeG Qah QbR Qcm QfT Qiv QdV Qad Qaq QQ Qac Qae QrG Qaf Qkp QmQ Qas QnJ QcYw QYs Qia Qbae Qb4H Qqp Qd1 Qar QmT Qpk QFF QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q84.

Import QcZz QTu.

Lemma YjH6(s t:S)dir hp top parts records zones index ws item(tx:word 64):
YQt s dir tx(dimword 64) ->
Yqw s dir(w2n tx)parts records zones index ->
YlK s dir ->YaC s ws item ->YaC t ws item ->
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory t a=memory s a) ->
YlK t dir/\Yps t dir tx/\
(forall area,YdQ s dir area ->YdQ t dir area).
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
destruct(Yic3 s t dir hp top parts records zones index ws item tx Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep)as(L&Scan).
refine(conj L(conj Scan _));intros area Reads;destruct Frozen as(h&Dir&_&Name&Ready).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yo in H,T;rewrite H in T;now injection T).
subst h;exact(Yiph s t dir area hp top parts records zones index Reads Dir Name Ready M Pt Grow Dom Byte A I Keep).
Qed.

Lemma YjH7(x mid ep fin tailfin before:S)bs pl rows n bo arr tx log buf msg fence first
frames dir packet ws item:
mapped x ->YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
Y3M bs arr tx msg fence first dir x ->YlK x dir ->YQt x dir tx(dimword 64) ->
YaC x ws item ->YaC before ws item ->
Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->
Yj4 mid ep ->YIr mid ep log ->
evaluate(Ypc,ep)=(None,fin) ->Yl tailfin=Yl fin ->
w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YlK before dir/\Yps before dir tx/\
(forall area,YdQ x dir area ->YdQ before dir area).
Proof.
intros M(_&_&_&address&lo&prior&Lower&Rx&Floor&Gap)
(hp&parts&records&zones&index&H&Max&Frozen&Group&Span)
Layout Zone Old New F Epi(_&_&_&Mono)Pass Root Back Bound End Dom Byte Write Keys.
pose proof Frozen as(h&Dir&Limit&Name&Ready).
pose proof(proj1 Dir)as Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite F).
pose proof(YQ _ _ _ _ Epi Mid)as Me.
assert(RootKey:forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals ep)k).
{ intros k I;rewrite Keys by exact I;rewrite(f_equal(@globals 64 HostMemory.HostMemory)Back:globals tailfin=globals fin).
refine(Yap k(fun _=>false)_(Ypc,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Ypc=true).
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
assert(Hmid:Yo mid hp)by(change(Yo(Yl mid)hp);rewrite F;exact H).
destruct(Mono(w2n hp)(ex_intro _ hp(conj Hmid(conj(N.le_refl _)Max))))as(top&Pt&Grow&_).
assert(Ptr:Yo before top).
{ unfold Yo;rewrite RootKey by(right;right;left;reflexivity);exact Pt. }
destruct(evaluate_invariants _ _ _ _ Epi)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Root)as(D2&_&B2&_).
refine(YjH6 x before dir hp top parts records zones index ws item tx Zone Frozen Layout Old New M H Ptr Grow _ _ _ _ _).
- rewrite Dom,(f_equal(@memaddrs 64 HostMemory.HostMemory)Back:memaddrs tailfin=memaddrs fin),D2,D1;exact(f_equal(@memaddrs 64 HostMemory.HostMemory)F).
- rewrite Byte,(f_equal(@be 64 HostMemory.HostMemory)Back:be tailfin=be fin),B2,B1;exact(f_equal(@be 64 HostMemory.HostMemory)F).
- rewrite RootKey by(right;right;right;left;reflexivity).
rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)F:globals mid=globals x).
exact(Yap(strlit "bal_accounts")Yhh ltac:(vm_compute;reflexivity)(epilogue_call,mid)(proj1 Mid)ltac:(vm_compute;reflexivity)_ _ Epi).
- rewrite RootKey by(right;right;right;right;left;reflexivity).
rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)F:globals mid=globals x).
exact(Yap(Yag false)Yhh ltac:(vm_compute;reflexivity)(epilogue_call,mid)(proj1 Mid)ltac:(vm_compute;reflexivity)_ _ Epi).
- intros b len J a Cell.
pose proof(proj2(Span b len J))as Small.
rewrite Write by(intros i I ->;unfold YB in Cell;rewrite Yq in Cell by lia;lia).
rewrite(f_equal(@memory 64 HostMemory.HostMemory)Back:memory tailfin=memory fin),(YNS ep fin Root).
assert(Through:YIr x ep log).
{ intros p k extra Min Size Fit G.
destruct(Pass p k extra Min Size ltac:(intros h P;apply Fit;change(Yo(Yl x)h);rewrite<-F;exact P)
(YetX x mid log p k extra F G))as(Next&Keep).
split;[exact Next|intros c I;exact(eq_trans(Keep c I)(f_equal(fun z=>memory z c)F))]. }
refine(proj1(YgXX x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior _ b len Rx Group J Through _)a Cell).
intros u q Pu R Registered c k Seg.
pose proof(proj1(YIt x u q c k R Seg)).
pose proof(Floor _ Registered);left;lia.
Qed.
End Qcs0.

Module Qcs1.
Import QlG Q8v Qee QcZl Qpk Q5S Qdr QcY3 Qxs QzO QH7 QuM Qq8.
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
Import QaA Qgd QcM Qb4H QfJ Qb6 Qqp QbpB Qar QdC QSD Qxw Qbe Qaj QcO QaC QbB Qa4 QQ QaL Qcm Qab QJ Qac Qfy Qb8g Qiv Qie QcZ4 Qia QcZ5 Qpk QN QG Qad Qct Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcZz QnJ QYs QFF.
Import HostMemory.

Import Qca0 QTu Qcs0.

Definition YjH8(x tailfin:state 64 HostMemory.HostMemory)bs arr tx msg fence first ws item:=
forall dir before packet,Y3M bs arr tx msg fence first dir x ->YlK x dir ->YQt x dir tx(dimword 64) ->
YaC before ws item ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YlK before dir/\Yps before dir tx/\
(forall area,YdQ x dir area ->YdQ before dir area).

Theorem YjH9 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor
(Live:state 64 HostMemory.HostMemory->Prop)last tailfin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YbM bs tx log bo arr floor ->
(lower<=clock head ->Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head)) ->
Y99 start head lower bs tx msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Yaw x) ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->lower<=clock last ->Yl tailfin=Yl last ->
YkB tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
exists x ws item,QbB.driver_prefix head x/\Yao Yar x=true/\
clock last<clock x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJs x tailfin tx/\YbY tailfin tx) /\YaC x ws item/\YaC tailfin ws item/\
Yien x tailfin tailfin bs pl rows n bo arr tx log buf msg fence first/\
YjH8 x tailfin bs arr tx msg fence first ws item.
Proof.
intros D start Site Bounds Seed Packets Steps Ready Run Cut Back.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
destruct(Yh4M head last ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Hist&Links).
pose proof Bounds as(Before&B1&B2&B3&_).
pose proof(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before ltac:(lia)Seed Packets Steps x Hist On ltac:(lia))as Chains.
destruct(Packets x Hist On ltac:(lia))as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
pose proof(Chains ev rec tail(conj E(conj Cur Spill)))as Store.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
destruct(Yieq mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mm Bounds(Yce x mid Frame Links)
(Yh2 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Epi)
as(EpLinks&Owner&Move&Protect&Groups&ws&item&Old&New).
destruct(Yica ep fin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YQ _ _ _ _ Epi Mm)Root(eq_trans Back End)Owner)as(Final&Save&w&q&Prev&Done).
destruct(live_cache_unique ep ws item w q New Prev)as(-> & ->).
assert(Pass:Yb6 x tailfin bs tx msg fence first).
{ exact(YeL x mid tailfin _ _ _ _ _(Ya1 x mid _ _ _ _ _ Frame)
(YeL mid ep tailfin _ _ _ _ _ Move Save)). }
assert(Accounts:account_snapshot x tailfin bs tx).
{ exact(Yci x mid tailfin bs tx
(YdZ x x mid bs tx Frame(Yjj x bs tx))
(Yia4 mid ep fin tailfin bs pl rows n bo arr tx log buf msg fence first _
(Yh2 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)
Epi Groups Root(eq_trans Back End))). }
assert(OldSegment:YJs x tailfin tx).
{ intros base len a Lo Size Fits Inside.
pose proof(YieA mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mm(Yce x mid Frame Links)Bounds
(Yh2 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)
Epi base len Lo Size Fits a Inside)as Keep.
change(memory(Yl tailfin)a=memory(Yl x)a).
rewrite Back,End,<-Frame;change(memory fin a=memory mid a);now rewrite(YNS ep fin Root). }
assert(TxFields:YbY tailfin tx).
{ pose proof Owner as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_)).
refine(YhD ep tailfin tx(proj1(EpLinks bs tx Bs Ts))_).
intros spec In;unfold QY.Yj.
assert(EqMem:memory tailfin=memory ep).
{ change(memory(Yl tailfin)=memory ep);rewrite Back,End;exact(YNS ep fin Root). }
now rewrite EqMem. }
split;[exact Final|exists x,ws,item;refine(conj Pr(conj On(conj Lt(conj(conj Pass(conj Accounts(conj OldSegment TxFields)))(conj _(conj Done _))))))].
- change(YaC(Yl x)ws item);now rewrite<-Frame.
- split.
{ pose proof Final as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_)).
intros low(addr&LiveFloor).
exact(Yiep mid ep fin tailfin bs pl rows n bo arr tx log buf msg fence first _ floor ws item
Mm(Yce x mid Frame Links)Bounds Epi Groups
(Yh2 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)
Root(eq_trans Back End)Bs Ts Old Done low(ex_intro _ addr(YY4 x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame LiveFloor))). }
intros dir before packet Reads Layout Zone.
assert(Cx:YaC x ws item)by(change(YaC(Yl x)ws item);now rewrite<-Frame).
intro NewCache;exact(YjH7 x mid ep fin tailfin before bs pl rows n bo arr tx log buf msg fence first _ dir packet ws item Mx Store Reads Layout Zone Cx NewCache Frame Epi Protect Groups Root(eq_trans Back End)).
Qed.
End Qcs1.

Module Qcs2.
Import Qee Q5S Qdr QuM.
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
Import QaA QcM Q8T QbV Qar QT QU Qcc QkA Qbe QaF QaC QbB Qa4 QaL Qcm Qai Qeh QJ QaV Qac QtQ Qfy QeW QcTT Qca0 Qiv QqW Qie Qca3 Qca4 Qb7 Qfc Qcy Qaa QN Qb4y QG Qaz Qct Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qca5 QTu Qcs0 Qcs1.

Theorem YjHA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
Yne head ->Y3Q head ->YIg head ->
w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->
Y99 start head lower bs tx msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Yaw x) ->
evaluate(driver,head)=(Some(panSem.Return result),last) ->Yl tailfin=Yl last ->
YkB tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
exists x ws item,QbB.driver_prefix head x/\Yao Yar x=true/\
clock last<clock x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJs x tailfin tx/\YbY tailfin tx) /\YaC x ws item/\YaC tailfin ws item/\
Yien x tailfin tailfin bs pl rows n bo arr tx log buf msg fence first/\
YjH8 x tailfin bs arr tx msg fence first ws item.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
destruct(Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(_&Init).
destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(YjH9 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(w2n tx)Live last tailfin result
D(Yn _ _ _ _ _ _ Sys Path) (conj Before(conj JEnd(conj Gap(conj Arr Arr))))Init Packets Steps Ready Drive ltac:(lia)End).
Qed.
End Qcs2.

Module Qcs3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QcM Qol Qfn QY QbG QZ Qbp4 QFF Qfy QaR Qaq Qas Qad QfJ.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.

 
Theorem YjHB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet(stop:word 64):
let base:=YS bs pl rows n bo arr tx log builder fence first in
Y7 s bs tx msg fence first(Yah base packet stop) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall ws item,YaC s ws item ->
forall b len,YZ item b len ->YU b len packet 96) ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
YkB t bs pl rows n bo arr tx log builder msg fence first/\
(forall w q,YaC t w q ->YaC s w q).
Proof.
intros base RT Packet End D Byte Keep Keys World Gap(ws&item&G&Placed&Live&Tables).
pose proof RT as(h&old&fresh&warm&_&_&_&Bl&Tr&Msg&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
specialize(Gap ws item Live).
enough(Both:YaC t ws item/\YkB t bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(proj2 Both)|].
intros w q Q;destruct(live_cache_unique t ws item w q(proj1 Both)Q)as(-> & ->);exact Live. }
destruct Live as(hp&H&A&Cap&Low&Cache).
pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Final:YaC t ws item).
{ exists hp;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(Yis s t hp hp ws item Cache(N.le_refl _)World D Byte _)))).
intros b len a Reg[L R];apply Keep;intros i I E;subst a.
rewrite Yq in L,R by lia.
destruct Reg as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);unfold YU in Gap;lia]. }
split;[exact Final|].
exists ws,item;split;[exact G|split].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Keep;intros i I E;subst a;rewrite Yq in R by lia;lia.
- split;[exact Final|].
pose proof(YPH s bs tx msg fence first base(fun b len=>b=packet/\len=w2n stop-w2n packet)
_ RT Tables)as Both.
pose proof(Yh43 s t bs tx msg fence first _ packet(w2n stop-w2n packet)Both
(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
exact(Yej t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
End Qcs3.

Module Qcs4.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA QaB QfJ Qbp5 Qar QY QT Qa3 QU Qcc Qbf Qe0 Qau QbG Qbe Qaj QaM QbB Qa4 QQ Qi1 QcI QaL QmW Qbv Qab Qai Qav3 QFF QbD Qaf QbnM QJ QaV QJ7 Qpx Qac Qfy QeW Qcs3 QcSh QgB Qfc Qaa QaR QN Qaq Qas QG Qaz Qxz QbO Qbp QVA Qauu Qaur Qbpw QaS QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YjHC {F}(s t:state 64 F)msg ptr packet:
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros M Msg Region Cell Low Run.
destruct(Yh5L s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room
&Layout&Span96&Keys).
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeFk post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yl t)=memaddrs(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yl t)=be(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];
change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbG k _(Ybx k 5)YkP(Check k K)post last _(YP _ _(proj1 M)_ _ ResultAt)Result). }

exists en,mid,frame,stop.
exact(conj At(conj Body(conj Message(conj Layout(conj Room(conj Span96(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT))))))))).
Qed.

Theorem YjHD input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists after tailfin child before packet msg(stop:word 64),
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")packet/\Ya after(strlit "msg")msg/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaJ(w2n packet+96)(globals after) /\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(YiN9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(wrapper&last&msg&fence&first&Site&Wrap&Exit&TimeW&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YH7 start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8s input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.

destruct(YjHC entry returned msg ptr out Mw eq_refl Region Cell Low R)
as(en&mid&frame&stop&E&Body&Name&Prefix&Room&Len&Dom&Byte&Keep&KeysR).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.

pose proof(Yn _ _ _ _ _ _ In E)as Visit.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
assert(U1:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E0 B;exact(U p x f args b ls sh C0 S A E0 ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
destruct Prefix as[Heap Top Align Span Bs Ts _ _ _].
destruct(YeGN input ctxt s0 k lower en mid frame msg stop D U1 P1
(Yn _ _ _ _ _ _ At Visit)Name Sized Top Align ltac:(lia)Body ltac:(lia))
as(after&last0&Opened&Ret&_&Mid&_& (_&MA) &_&_&_&_&Fr&_).
exists after,last0,frame,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),out,msg,stop.
split;[exact(Yn _ _ _ _ _ _ Visit Opened)|split;[exact Ret|split;[exact I|split;[apply YaS|]]]].
refine(conj MA(conj Room(conj Len _))).
split;[exists stop;split;[exact(table_heap_after _ _ _ _ Fr)|lia]|].
split;[|split;[|split]].
- change(memaddrs returned=memaddrs(Yl last0));rewrite<-Mid;exact Dom.
- change(be returned=be(Yl last0));rewrite<-Mid;exact Byte.
- intros a Away;change(memory returned a=memory(Yl last0)a);rewrite<-Mid;exact(Keep a Away).
- intros key K;change(FLOOKUP(globals returned)key=FLOOKUP(globals(Yl last0))key);rewrite<-Mid;exact(KeysR key K).
Qed.
Theorem YjHE input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg(head:state 64 HostMemory.HostMemory)tx log buf fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->

reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
Ya after(strlit "msg")msg ->
YkB tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(exists x ws item,QbB.driver_prefix head x/\Yao Yar x=true/\
lower<clock x/\YaC x ws item/\YaC tailfin ws item) ->
exists before packet,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
YaJ(w2n packet+96)(globals after) /\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) /\
(forall stop:word 64,w2n packet+96<=w2n stop ->
Y7 tailfin bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
forall ws item,YaC x ws item ->forall b len,YZ item b len ->YU b len packet 96) ->
YkB before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YaC tailfin w q)).
Proof.
intros D start At U P Cut Run Cat Cache Lo A T Msg Owner(x&ws&item&Pr&On&Lt&Old&New).
destruct(YjHD input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(a&t&c&before&packet&m&top&A2&T2&B&O&Name&Room&Len&Init&Dom&Byte&Keep&Keys).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(a=after)by exact(YMV sys a after(proj1 Ms)
(Yn _ _ _ _ _ _ A2(Yqm a))(Yn _ _ _ _ _ _ A(Yqm after))).
subst a;rewrite T in T2;injection T2 as Ec Et;subst t.
unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
exists before,packet;refine(conj B(conj O(conj Room(conj Init(conj Dom(conj Byte(conj Keep(conj Keys _)))))))).
intros stop Size RT Clear.
refine(YjHB tailfin before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
RT Room Size Dom Byte Keep Keys(Yh46 sys after tailfin before child Ms A T B)_ Owner).
intros w q Q;destruct(live_cache_unique tailfin ws item w q New Q)as(-> & ->).
exact(Clear x Pr On Lt _ _ Old).
Qed.
End Qcs4.

Module Qcs5.
Import QlG Q8v Qee Q5S Qdr QpL QcZv QAb QzO QH7 QBE QuM Qq8 QnJ QYs.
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
Import QaA Q8T QbV Qar QT QU Qcc QkA QbG Qbe QaF Qaj QbB Qa4 QQ QaL Qab Qai Qeh Qaf QJ QaV Qfy QeW QrG Qcs4 QcTl Qca5 Qiv Qca3 Qb7 Qfc Qcy Qaa QaR QN QG Qaz QbO Qct Qfn Qb6 Ql7 QcYu Qan Qie Qs9 Qaq QfJ QcM Qas QcZz Qca7 QcL Qad Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QTu Qcs0 Qcs1 Qcs2.

Theorem YjHF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall h w q,Yo sys h ->YbU sys h w q ->YiV bs buf q) ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
Yne head ->Y3Q head ->YIg head ->
w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->
Y99 start head lower bs tx msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Yaw x) ->

exists before packet tailfin x,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
QbB.driver_prefix head x/\Yao Yar x=true/\lower<clock x/\
live_history Live head x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJs x tailfin tx/\YbY tailfin tx) /\
(forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->
Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
Yibi start head lower bs pl rows n bo arr tx log buf msg fence first ->
YkB before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->Ym8 bs arr tx packet q/\YiV bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpA tx prev q) /\
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\
Yrv tailfin before tx packet/\
Yien x tailfin before bs pl rows n bo arr tx log buf msg fence first/\
(forall dir,Y3M bs arr tx msg fence first dir x ->YlK x dir ->
YQt x dir tx(dimword 64) ->YlK before dir/\Yps before dir tx/\
(forall area,YdQ x dir area ->YdQ before dir area))).
Proof.
intros D start Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr(Min&Ord)Packets Steps Ready.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
destruct(Yiet input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)
as((tailfin&last&result&Child&Drive&End) &_&Identity&_).
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
destruct(YjHA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End)
as(Owner&x&ws&item&Pr&On&Lt&Pass&Old&New&Iterator&Transfer).
assert(Enough:lower<clock x)by lia.
destruct(YjHE input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg head tx log buf fence first
D Sys U P Cut Run Prior Cache Lo Tail Child Msg Owner
(ex_intro _ x(ex_intro _ ws(ex_intro _ item(conj Pr(conj On(conj Enough(conj Old New))))))))
as(b&packet&B&O&Fit&Alloc&Dom&Byte&Write&Keys&Publish).
exists b,packet,tailfin,x;refine(conj B(conj O(conj Fit(conj Child _)))).
refine(conj Pr(conj On(conj Enough(conj(proj1(Ready x Pr On Enough))(conj Pass _))))).
intros stop owns Size RT Region Remain.
pose proof Group as(_&_&_&_&_&_&_&BT&TF&FM&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Init).
assert(Heads:forall y,QbB.driver_prefix head y ->Yao Yar y=true ->lower<clock y ->
Yrk start bs pl rows n bo arr tx log buf msg fence first y).
{ intros y Py Oy Ly.
destruct(Ready y Py Oy Ly)as(Hist&_).
pose proof(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Init Packets Steps y Hist Oy ltac:(lia))as Chains.
destruct(Packets y Hist Oy ltac:(lia))as(Full&Stack&Own&Order).
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(Yibj input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Site U P Front Before After Heads Remain)as Carry.
pose proof(Yibe after head lower packet
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Tail))Alloc
(Yn _ _ _ _ _ _ At Head)Carry)as Grow.
destruct Owner as(w0&q0&_&_&_&Tables).
pose proof(Yid tailfin bs tx msg fence first _ _ Tables(proj1 Pass _ RT))as Both.
assert(CacheHeads:forall y,QbB.driver_prefix head y ->Yao Yar y=true ->lower<clock y ->
exists w q,YaC y w q).
{ intros y Py Oy Ly.
destruct(Heads y Py Oy Ly)as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_&_&_&Chains).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Chains ev rec tail(conj E(conj Cur Spill)))as((w&q&_&_&C&_) &_).
exists w,q;exact C.
}
assert(Bands:forall y,QbB.driver_prefix head y ->Yao Yar y=true ->lower<clock y ->
forall w q,YaC y w q ->Ym8 bs arr tx packet q/\YiV bs buf q).
{ refine(Yiez start sys head lower bs arr tx packet buf(path_mapped _ _ _ _ M Site)
Min Ord BufStart BufEnd ltac:(lia)Cache BufGap Identity CacheHeads Grow). }

assert(Clear:forall y,QbB.driver_prefix head y ->Yao Yar y=true ->lower<clock y ->
forall w q,YaC y w q ->forall c k,YZ q c k ->YU c k packet 96).
{ intros y Py Oy Ly w q Q c sz Seg.
pose proof(proj1(Bands y Py Oy Ly w q Q)c sz Seg);unfold YU;lia. }
assert(Rt:Y7 tailfin bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)).
{ refine(Yej tailfin bs tx msg fence first _ _ Both _).
intros p n0[J|(-> & ->)];[left;now left|right;exact Region]. }
destruct(Publish stop Size Rt Clear)as(Own&Back).
split;[exact Own|split].
- intros w q Q;destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
exact(Bands x Pr On Enough ws item Old).
- split.
{ intros v prev w q PriorCache Q.
destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
destruct Identity as(v0&prev0&Seed&HeadSeed).
destruct(live_cache_unique sys v prev v0 prev0 PriorCache Seed)as(-> & ->).
exact(Yiee head lower tx packet prev(path_mapped _ _ _ _ M Site)
ltac:(lia) (ex_intro _ v HeadSeed)CacheHeads Grow x Pr On Enough ws item Old). }
split;[exact(conj Rt(conj Dom(conj Byte(conj Write Keys))))|].
split.
{ refine(Yiei tailfin b bs tx msg fence first _ packet(w2n stop-w2n packet)
Rt(or_intror(conj eq_refl eq_refl))ltac:(lia)Fit ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys). }
split;[exact(Yieo x tailfin b _ _ _ _ _ _ _ _ _ _ _ _ Iterator Back)|].
intros dir Reads Layout Zone.
destruct Own as(w&q&_&_&LiveB&_).
destruct(live_cache_unique tailfin ws item w q New(Back w q LiveB))as(-> & ->).
exact(Transfer dir b packet Reads Layout Zone LiveB ltac:(lia)ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys).
Qed.
End Qcs5.

Module Qcs6.
Import QlB QlG Q8v Qee Q5S Qdr QpL QcZv QAb QzO QH7 QBE QuM Qq8 QnJ QYs.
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
Import QaA Qb6 Q8T QbV Qar QT QU QdC Qcc QkA Qan Qbe Qaj QbB Qa4 QQ QaL Qai Qeh QJ Qfy QeW Qca5 Qca6 QcYv Qsv Qov Qjf Qiv Qe4 QqW QtO QcVE Qtx Qj1 Qb7 Qfc Qcy Qaa QaI QaR QN QG Qaz QbO Qct QfA Qq6 QbM QaF Qac Qia Qmq QaC Qab QuV Qm7 QrG Qie Qs9 QcM QcZz Qca7 QcL Qad Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrz QTu Qcs0 Qcs1 Qcs2 Qcs5.

Theorem YjHG input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns(Live Extra:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall h w q,Yo sys h ->YbU sys h w q ->YiV bs buf q) ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
Yne head ->Y3Q head ->YIg head ->
w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->
Ykb head lower Live ->
Yi4 head msg owns ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
YqB start lower ->YZk start lower ->
YiLN head lower bs tx msg fence first Live ->
Ygi start(high+1) ->YvN start high ->
((forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a high ->
exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1)) ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Live x/\Extra x) ->

(forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) /\
exists before packet tailfin x,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
QbB.driver_prefix head x/\Yao Yar x=true/\lower<clock x/\
live_history Live head x/\Live x/\Extra x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJs x tailfin tx/\YbY tailfin tx) /\
(forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->
Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
YkB before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->Ym8 bs arr tx packet q/\YiV bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpA tx prev q) /\
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\
Yrv tailfin before tx packet/\
Yien x tailfin before bs pl rows n bo arr tx log buf msg fence first/\
(forall dir,Y3M bs arr tx msg fence first dir x ->YlK x dir ->
YQt x dir tx(dimword 64) ->YlK before dir/\Yps before dir tx/\
(forall area,YdQ x dir area ->YdQ before dir area))).
Proof.
intros D start lower Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean Prefix.

pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
set(floor:=w2n tx).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&directory&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbM bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr Arr)))). }
destruct(Yif0 input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean)
as(Packets&Buff&Writers&_&Steps).
pose proof(proj2(Yibm start head lower bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Writers))as Move.
assert(Storage:forall a,YdD Live head a high ->
exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Same&Hist).
pose proof(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x Hist On Time)as Chains.
destruct(proj1(proj2(Heads x Hist On Time)))as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Chains ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1)).
{ refine(Yibo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D M Site U P Front Before After Fuel Buff Writers _).
intros x Pr On Time Hist.
destruct(Packets x Hist On ltac:(lia))as(Full&Stack&Own&Order).
pose proof(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x Hist On ltac:(lia))as Chains.
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Every:forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x).
{ intros x H O T;exact(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x H O T). }
split;[exact Every|].
specialize(Prefix Every Storage).
assert(Stored:forall a,YdD Live head a lower ->
exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Eq&Hist);apply Storage;exists x.
split;[exact Pr|split;[exact On|split;[unfold lower in*;lia|exact(conj Eq Hist)]]]. }
specialize(Prefix(fun sel=>Yibq head lower bs pl rows n bo arr tx log buf msg fence first Live sel
(path_mapped _ _ _ _ M Site)Stored Moves)Moves).
assert(Ready:forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Yaw x).
{ intros x P0 On Lt;destruct(Prefix x P0 On Lt)as(H&L&_);exact(conj H(proj2(proj2(Tables x L)))). }
destruct(YjHF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first Live
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Packets Steps Ready)
as(b&packet&tailfin&x&B&O&Fit&Child&Pr&On&Lt&H&Pass&Publish).
exists b,packet,tailfin,x.
refine(conj B(conj O(conj Fit(conj Child(conj Pr(conj On(conj Lt(conj H(conj(proj1(proj2(Prefix x Pr On Lt)))(conj(proj2(proj2(Prefix x Pr On Lt)))(conj Pass _))))))))))).
intros stop finalRegions Size RT Region;exact(Publish stop finalRegions Size RT Region(Move(fun u Pre Enabled Time=>proj1(Prefix u Pre Enabled Time)))).
Qed.
End Qcs6.

Module Qcs7.
Import QTu QrH QcZs Qcah Q6Q Qp7 Qkt Qvd Qr3 QaV QuN QrT Qb9 Qcai QlG Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QH7 QBE QuM Q5x QeG Qq8 QnJ.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qb6 Qfn Q8T QbV Qar Qb8 QT QU QdC Qcc QkA Qan Qbe QaF Qaj QbB Qa4 QQ QaL Qcm Qab Qai Qcu Qeh QJ Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qb7 Qfc Qcy Qaa QaR QN QhQ QG Qba Qaz QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QaX QcTV QvL QfT Qae Qcba QcbX QcbY QcbZ QdV Qas QlD QYs QmF QdA Qcbc Qcc0 Qm7 QYt QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcx Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Qad Q84.
Open Scope N_scope.
Import Qoi QmL QcTT QlG Qca3.
Local Opaque evaluate Yi guestAst.

Import QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM.

Import Q77 QiI QiC Qmq QFF QZ QaR Qac Qad QQ.

Import Qcgs Qcgt Qch2 Qch5 Qkj Qsl Qoi Qch6 QTu Qcs0 Qcs1 Qcs2 Qcs5 Qcs6 Qcgq.

Theorem YjHH input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):
let bytes:=w2n stop-w2n reservation in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
let Live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycj x in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
Yb1 start high ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
(forall x,reached driver head Yca x ->Ybt x log) ->
Yi4 head msg owns ->
(Yne(Yc4 head) ->YoI head bs msg(Yc4 head)) ->
(forall ev,YF head ev ->Ybg head ev msg) ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->
Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym5 owns head ->
Yh8 sys(YcW(YhV sys)) ->
(forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->
forall w q,YaC sys w q ->YiV bs key q) ->
(forall q,target_clear sys bs tx arr q ->forall b len,YZ q b len ->owns b len) ->
(forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->
let WideLive:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yaw x) /\Ycj x in
WideLive head ->Ye3 dir(w2n arr+128) (w2n tx)wide head ->
YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->
w2n(YE bs)+64<=w2n log ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before ->
Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->
exists tailfin x,
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
QbB.driver_prefix head x/\Yao Yar x=true/\lower<clock x/\
live_history Live head x/\YlK x dir/\
Y3M bs arr tx msg fence first dir x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YJs x tailfin tx/\YbY tailfin tx) /\Live x/\
Yyk sys head x bs tx arr) /\
YkB before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->Ym8 bs arr tx reservation q/\YiV bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpA tx prev q) /\
w2n msg+176<=w2n reservation/\
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\
Yrv tailfin before tx reservation/\
YsX(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\
Ybz before msg/\
Yl8 before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\
YlK before dir/\Yps before dir tx/\
(forall area,Yh8 sys(YcW area) ->YdQ x dir area) /\
(forall area,Yh8 sys(YcW area) ->YdQ before dir area).
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycu _ _ _ U0 P0)as(U&P).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yijc input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first
D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low)
(Yn _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbM bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Ygm start driver head).
{ exists out;exact(conj Out(Yn _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yh8 sys(YcW bound) ->
YdQ head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yipi head dir bound tx(proj1(YiOw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head
ltac:(intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdQ head dir(YcW(YhV sys)tx) /\(forall m,Ya after(strlit "msg")m ->Ybz head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YiOw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
(YhV sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YiOs head dir tx _ Area)as Seed.
destruct(Yiet input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)
as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yo sys hp ->YbU sys hp w q ->YiV bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yo in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhdD sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,
Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(Yibr head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base
(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QdV.Yeo head hp dir parts records zones b len \/
Qas.YZ index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycj x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Ye3 dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yibt head(w2n tx)owns).
pose proof(YhdB sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yibv head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yibu head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yb5 20 base q ->Yb5 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yi4 head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Ym5 owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YPx input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
Yqx).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXp input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygm start Qcx.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHj input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YigM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head high Mhead Own Room Bound Geo Setters)as Pending.
 
assert(ReadParts:forall cut,high<=cut ->Ykb head cut Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a cut ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a(cut+1) ->Ygj sel a) ->
(forall a,reached driver head Ybv a ->Ybt a log ->
YEQ a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv) /\
Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YD QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycu _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:Yb1 start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
Yqx).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybv a ->Ybt a log ->
YEQ a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv).
{ intros a Here Names.
refine(YHj input ctxt s0 k cut Ybv a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))
Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->
YXo Qcx.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qau.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(Yi0A bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Ye3 dir(w2n arr+128) (w2n tx)owns a).
{ exact(YOc a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(Yidb bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Yipg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(YieP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE=>
YigO bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YiqH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(Qau.Yae _ _ _ D)
ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YB in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YA4 Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)
x Past OnX ltac:(lia)). }
destruct(YigK bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending
(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>
let Read:=YA4 Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead
(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(YlD _ _ _ _ O)))))))x Hist On ltac:(lia)in
conj(YOc x dir(w2n arr+128) (w2n tx)sel owns Incl Read)
(ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(YS6 _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(Yiay bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O)))as Step.
destruct(Yiaw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<clock x ->
Yyk sys head x bs tx arr) /\
Yic0 Live head dir(w2n tx)high(w2n arr+128)sel/\
(forall x,live_history Live head x ->Yao Yar x=true ->lower<clock x ->
Ye3 dir(w2n arr+128) (w2n tx)sel x) /\
Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)
as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya7 head ht tx item originItem(YaQ _ _ _ Ri)
(YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:Yiau bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Ynv _ _ _ _ pre a Same
(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)
pre Hist On ltac:(lia))). }
assert(Residual:YiVd bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(Yiav bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal
(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q2A.Yiiu bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(YAg pre a dir _ Frame
(Y4S _ _ _ _ _(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yiiv bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiVe input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:Ykb head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yej x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) /\Yyk sys head x bs tx arr/\YQt x dir tx(dimword 64) /\YlK x dir/\Y3M bs arr tx msg fence first dir x/\
(forall bound,Yh8 sys(YcW bound) ->YdQ x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1)) ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:Ygj sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yo in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(Yic2 Live head dir tx high(w2n arr+128)sel Mhead Selected
(Yic1 head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YicY Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdD Live head a high)by(exists a;exact(conj(YS6 Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yipj Live head dir bound(w2n tx)high(w2n arr+128)sel
Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yej x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjHG input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)
as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YF3 sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yej y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(Yiaq input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yiip bs pl rows n bo arr tx log buf msg fence first head lower Live start
Mhead Actions Heads Every)as NonLog.
pose proof(Yiij bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter
ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)
ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi)))
(fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yiih bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yiif bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(Yii7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head lower Mhead Readers)as Steps.
pose proof(Yen7 Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Yci head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaO _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&_).
pose proof(YiqI final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
(YQ _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:Ybz before msg).
{ assert(Continue:Yipm head msg high).
{ refine(Yipr bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (YlD _ _ _(high+1)Past0)).
- refine(YiqC bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D U P Site Bound Geo Sub
(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun z OriginZ=>StorageExit z(YlD _ _ _ high OriginZ))
(N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter
(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yipp final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
SourcePub End0 Room Size _).
refine(Yipo head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live
Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yh8 sys(YcW area) ->YdQ before dir area)
by(exact(fun area S=>MoveBound area(AtBound area S))).
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound AtBuilder)))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yiiq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L)
(fun addr Seed0=>YiiG bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
head lower Live input ctxt s0 k D M Site Digit Low Before After
(YiiI bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z)
(YiiL bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiO bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query
(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L))))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiV bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query
(fun z L=>proj1(Tables z L))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiia bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))
Heads Every(fun _ z=>z)
(Yiid bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
Query Light(fun z L=>proj1(Tables z L))
Heads Every(fun _ z=>z)
(Yiin bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables
Heads Every(fun _ z=>z)
(Yiio bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End Qcs7.

Module Qcs8.
Import Q6f Q2i Qcga QMh QfT QAJ QDJ Q8a Qsl Qaz QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QAB QhV QvL QIP QaR.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm Q9k Q43 QT8 QUz Q3m Qir Qah Qaf Qaa Qaj QQ Qbb QY Qvw Qkj QaQ Qbd Q9p QCh QeW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcgb Qch7 Qch8 QchA Qch9 Qdf Qww Qjz Qx5 QzK Qvo QqK.

Import QK1 QchB.

Import QrN Qah QeG QAy Q6m Qbi Qac.

Import Q9X Q3c Q2r Qaz.

Import QchI QchN QlG QmL Q5S QAb QnQ.

Import QchO QchR Qch6.

Import QchS QchT QchU QcJ Qb9 Qcj.

Import QchW Qcha QcZw QzO QH7 QWT QfT QiC Qb7a QDR.


Import Qchd Qche Qchc Qchb Qchf Qcdw Qboy QchQ Qc8M Qsl QRV Q8v QchV Qa5 QeH Qb6 QEJ Q6K Q2o QwD Qchg Qt2 QcoQ QcoR QcoS.

Theorem YjHI(sys x tailfin before b last prior:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp oldDir prev oldPacket registry regions records zones oldX:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let P:=YnM last hp oldDir registry regions oldX in
Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YBG sys bs tx arr owns)packet(w2n stop-w2n packet) ->
Yb6 x tailfin bs tx msg fence first ->
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yo sys tx ->
Y8c sys bs arr prev last hp oldDir prior oldPacket registry regions records zones oldX ->
Yiws last sys hp oldDir bs arr buf records zones oldX ->
YYG sys bs tx arr P ->
YLj sys b ->Ybz b msg ->
Yl8 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
Yir6 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(YBt P).
Proof.
intros owns P Reg Pass Pub Frame Low Key KFront Front Room Size Ptr Saved Sources Clear Origin Warm Packet.
destruct(YirC sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P
Reg Pass Pub Frame Room Size ltac:(lia)ltac:(lia)Clear)as(R&Q).
refine(conj Warm(conj(conj R Packet)_)).
pose proof(Sources)as(ps&Buf&Cover&_&_&_&_&Back&_).
pose proof(Saved)as(_&_&_&Group&Accounts&_&_&_&_&Grow&_).
specialize(Grow tx Ptr).
assert(Old:forall c len,oldX c len ->88<=w2n c/\w2n c+len<=w2n tx/\YBt P c len).
{ intros c len Part.
destruct(proj1 Group)as(_&Sep&_);destruct(Sep c len Part)as(A&_&E&_).
split;[exact A|split;[lia|]].
intros d k J;destruct(Y8e oldX prior last hp registry regions oldPacket oldDir Group Accounts d k J)
as(_&_&_&Away).
exact(Away c len Part). }
destruct(Old buf 64 Buf)as(BLow&BEnd&BSafe).
pose proof R as(top&_&_&_&Top&_&_&_&TF&FM&_).
exists(available P packet top).
refine(YirB b bs tx msg fence first owns P packet top buf arr hp(w2n stop-w2n packet)
R Q(or_intror(conj eq_refl eq_refl))ltac:(lia)Top Low Key KFront Front Room BLow BEnd BSafe(proj1 Clear)_).
intros t ac T Ready Name c len Seg.
destruct(YCo last sys b Back Origin t ac T Ready Name)as(h0&H0&A&G).
destruct(Old c len(Cover h0 ac H0 A(or_intror G)c len Seg))as(L&E&Avoid).
destruct(Packet)as(y&parts&rs&zs&os&fs&index&Y&_&_&_&_&_&_&Nm&_&_&I&_&_&_&_&_&_&_&Away).
rewrite Nm in Name;injection Name as Eq.
assert(index=ac)by exact(Ya7 b y t index ac(YaQ b y index I)
(YaQ b t ac Ready)Eq).
subst index.
destruct A as(BL&BW&Wide&Live).
destruct(Yha last h0 _ _ _ _ Live BL Wide c len Seg)as(_&W&_).
specialize(Away c len Seg);unfold Yo in T;rewrite Top in T;injection T as<-.
refine(conj L(conj W(conj _(conj _ Avoid)))).
-
destruct R as(y0&_&_&_&Hp&_&_&_&_&_&M&End&_).
unfold Yo in Hp;rewrite Top in Hp;injection Hp as<-;lia.
- unfold YU in*;lia.
Qed.
End Qcs8.

Module Qcs9.
Import QcTp Q1H QcTv Qaq Qsl Qkj Qas QcTf QcTw Qdr.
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
Import Qs7 Qgd QcQD Qahk Qb5 QbV QbR Qar QnS QBS QT QKQ QU Qcc QbC Qau QKd Qan Qaj Qev QcTY QF0 QQb Qa1 QQ Qdn Qrr Qab Qai Qn1 Qc1 QJ QiB QqU QcTv Qfd QQd Qv2 Qaa QN QG QTl Q90 QjY Qavb QOf QPd Qad Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).
Import QcH8 Qg6.

Theorem later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv wrapper0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
YcG sys bs ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yhe wrapper0 ->Yaw wrapper0/\
exists tx,Yo sys tx/\FLOOKUP(globals wrapper0)(strlit "ts")=Some(ValWord tx) /\
account_snapshot sys wrapper0 bs tx/\(forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys wrapper0).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeFz start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&
Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YxU,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxU mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhE _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7h input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4s start sys target M Base At Origin)
as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YQ8 true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YtI start sys mid lower M Base FreshSite U P Tsys Fresh)as(base&H&Ts&_&Dfresh&Bfresh&Older).
pose proof Group as(_&_&_&_&_&_&BsEnd&_&_&Ts0&_).
rewrite Ts0 in Ts;injection Ts as<-.
assert(Bound:forall hp,Yo sys hp ->w2n bs+80<=w2n hp).
{ intros hp Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;lia. }
assert(Links:Yaw mid).
{ apply(Yhrw start sys mid lower M Base FreshSite U P Tsys Fresh);intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as<-.
split;[lia|exact(conj(Bound h1 Hh)SysLinks)]. }
destruct(YeHA input ctxt s0 k b sys ext_body ent pl target lower D Beacon Pl At Origin Tsys U P Visit)
as(nib0&N0&Nlow&Sponge&_).
pose proof(YiOz start sys target M Base At Origin)as AlT.
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge&Ce).
pose proof(YiQK input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)
AlT Lo Near Addr U P(Yce mid ent eq_refl Links)Call PostTime)as Post.
pose proof(YiQM input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)
AlT Lo Near Addr U P(Yce mid ent eq_refl Links)Call PostTime)as ReadSnap.
pose proof(YeGC bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev D Out(Yn _ _ _ _ _ _ Site Visit)
(conj Ge Ce)ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as Done.
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
destruct(Yd7g YF9 Yla Yhe ready last rv
returning_system_constructor_path Tail)as(wrapper&final&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Next From)as W.
assert(wrapper0=wrapper)by exact(Yef5 sys wrapper0 wrapper(proj1 Ms)Hit W);subst wrapper0.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bg&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Next Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M Base Full Hn)as Aln.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup&_).
split.
2:{ exists tx;split;[exact H|split].
- destruct WGroup as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- assert(Low:88<=w2n bs)by(pose proof(proj1 S)as(_&L1&L2&_);lia).
split.
2:{ intros q Clear c len x Seg Cell.
destruct(YeYJ start sys mid M Base FreshSite Fresh)
as(owner0&Tx0&Fields).
rewrite Ts0 in Tx0;injection Tx0 as<-.
pose proof(YiPc sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)as Seed.
pose proof(target_ext_code sys q input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit) (YiQI ent bs pl rows n bo arr tx log buf target Ge Lo Near)
Ce ltac:(lia)N0 ltac:(lia)ltac:(lia)Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)
AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(YdZ sys mid ent bs tx eq_refl Seed)
Fields Call PostTime c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg)as(Gap&_&End).
unfold YB in Cell.
exact(eq_trans(Keep x ltac:(lia))(eq_trans Same(Older x ltac:(lia)ltac:(lia)))). }
refine(Yci sys mid wrapper bs tx
(YiPc sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)_).
refine(Yci mid ready wrapper bs tx
(YdZ mid post ready bs tx eq_refl
(Yci mid ent post bs tx
(YdZ mid mid ent bs tx eq_refl(Yjj mid bs tx))ReadSnap))_).
exact(YiPd ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp
Tables Ptr Low Dom Byte(fun a _=>Keep a)). }
refine(Y5F ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hp next Ptr Hn ltac:(lia)
Dom Byte _(Yce post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yo in Ptr,E;rewrite Ptr in E;injection E as<-;exact(Keep a0 F).
Qed.
End Qcs9.

Module QcsA.
Import Qsl Qkj Qas QcTf Qdr.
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
Import Qgd QcQD Qb5 QbV Qar QT QU Qcc Qe0 Qau Qaj Qev QQ QcI QaL Qab Qai QbD QJ Qpx QqU QlG QcTE QwD QcT6 Qfd Qaa QN QG QTl Qxz Qad QavU Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QcH8 Qg6 Qcs9.

Theorem later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
YcG sys bs ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Ych process ->Yaw process/\
exists tx,Yo sys tx/\FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) /\
account_snapshot sys process bs tx/\(forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys process).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YhbL sys bo arr pl rows n bs cell S)as SeedArea.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YiOK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv YPm SeedArea
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
destruct(later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv call
D Beacon Pl SysLinks Out Site U P Cut Run S CellFit CallSite)as(Links&tx0&TxBase&TxName&Snap&Carry).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeN _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Ye9 val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YiNp wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet(YPm owner)Mw Message Region Field Lo G
(YWP call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)
as(en&mid&frame&hp&top&Seen&_&_&HF&Tables&Scan).
assert(en=process)by exact(YeH0 sys en process(proj1(path_mapped _ _ _ _ M At))
(Yn _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct HF as[H T A Span _ _ Dom Byte Older].
split.
2:{ pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as<-.
exists tx0;split;[exact TxBase|split].
- destruct Tables as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
change(Yo wrapper h0)in P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Yci sys call process bs tx0 Snap _).
exact(YiPd call process bs pl rows n bo arr tx0 log(BuilderKeyBuffer buf)hp
G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y5F wrapper process bs pl rows n bo arr owner log(BuilderKeyBuffer buf)G Tables hp top H T
(proj1 Span)Dom Byte _(Yce call wrapper eq_refl Links)).
intros h a P0 L K;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QcsA.

Module QcsB.
Import Qsl Qkj Qas QcTf Qdr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD Qb5 QbV Qar QT QU Qcc Qev Qai Qav3 Qaf QbnM QJ QqU Qcf Qfc Qaa QN QG QTl QcYg Qad QVA Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QcH8 Qg6 QcYy Qcs9 QcsA.

Theorem later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv after:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
YcG sys bs ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax after ->Yaw after/\
(forall tx,Yo sys tx ->FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\account_snapshot sys after bs tx/\(forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys after)).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.

pose proof(YibA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
destruct(later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process
D Beacon Pl SysLinks Out Site U P Cut Run S CellFit Body)as(Links&tx0&TxBase&TxName&Snap&Carry).
destruct(Ycu _ _ _ U P)as(Un&Pn).
destruct(YeGO input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D Un Pn(Yn _ _ _ _ _ _ Root Body)Name Empty G Process Tmid)
as(other&z&Tail&_&_&_&_&_&_&_&_&Group&hp&Frame&_).
assert(other=after).
{ apply(YMV sys other after(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body Tail)(Yqm other)).
- exact(Yn _ _ _ _ _ _ Hit(Yqm after)). }
subst other.
destruct Frame as[H T A Span _ _ Dom Byte Older].
split.
2:{ intros tr Htr;unfold Yo in Htr,TxBase;rewrite TxBase in Htr;injection Htr as<-.
pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as Eq;subst tx0.
split;[destruct Group as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg|].
split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Yci sys process after bs tx Snap _).
exact(YiPd process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp
G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y5F process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)G Group hp hp H T
(proj1 Span)Dom Byte _ Links).
intros h a P0 L K;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QcsB.

Module QcsC.
Import QcTy Qsl Qkj Qdr QDA QBg QlS Qas Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgd QcQF Qb5 QbV Qar QY QT QU Qcc Qau QbG QZ QlI Qaj Qev QcTY QQb QDQ QQ QaL Qyh Qab Qai Qf8 Qav4 Qaf QbnM QJ QaV Qavy Qac Qag QqU QcYy QcYz Qfc Qaa QN QiW QG QTl Qavb Qav5 QcYg Qbi QVA Qct.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QcH8 Qg6 Qcgh Qcs9 QcsA QcsB.

Theorem later_ready_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry ready:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
YcG sys bs ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax entry ->
reached Yax entry prepared ready ->Yaw ready/\(forall owner,Yo sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Yb8(YZ q)sys ready)).
Proof.
intros D start Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit Rdy.
destruct(later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry
D Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit)as(Live&StartRows).
pose proof(YibA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros x len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ych process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x f args cal ls sh C0 S0 A E B Arenas;exact(U p x f args cal ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGQ input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as Code.
assert(after=entry).
{ apply(YMV sys after entry Code).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body TailAt)(Yqm after)).
- exact(Yn _ _ _ _ _ _ Hit(Yqm entry)). }
subst entry.
pose proof(Yn _ _ _ _ _ _ Hit Rdy)as Scope.
assert(Success:evaluate(preparation,after)=(None,ready)).
{ apply(YeHj sys after ready Code);
[exact(Yn _ _ _ _ _ _ Hit(Yqm after))|exact Scope]. }
assert(Keep:forall finish,YBD false after finish tailfin(ValWord child) ->
memaddrs finish=memaddrs after ->be finish=be after ->Yaw finish ->
(forall owner,Yo sys owner ->target_step sys after finish bs owner arr) ->
Yaw ready/\(forall owner,Yo sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Yb8(YZ q)sys ready))).
{ intros finish(z&Z&Eq&_)Dom Byte Links Rows.
assert(z=ready)by exact(YdbP sys z ready Code(Yn _ _ _ _ _ _ Hit Z)Scope);subst z.
split.
2:{ intros owner Ptr.
split.
2:{ intros q Clear pbase len x Seg Inside.
rewrite(f_equal fst Eq:memory ready=memory finish).
destruct(StartRows owner Ptr)as(_&Seed&BeforeTargets).
exact(eq_trans(proj2(Rows owner Ptr)Seed q Clear pbase len x Seg Inside)(BeforeTargets q Clear pbase len x Seg Inside)). }
exact(Yci sys after ready bs owner(proj1(proj2(StartRows owner Ptr)))
(Yci after finish ready bs owner(proj1(Rows owner Ptr))
(unchanged_account_snapshot finish ready bs owner(f_equal fst Eq)
(eq_trans(YbD _ _ _ _ Rdy)(eq_sym Dom))
(eq_trans(QQb.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))))). }
exact(YG3 finish ready Eq(eq_trans(YbD _ _ _ _ Rdy)(eq_sym Dom))
(eq_trans(QQb.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))Links). }
destruct(YeGR after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ exact(Keep after Skip eq_refl eq_refl Live(fun owner _=>conj(Yjj after bs owner)(fun _ _ _ _ _ _ _ _=>eq_refl))). }
destruct raised;[pose proof(RaisedReturn eq_refl);congruence|].
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Ygb dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaO _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yt4 start after depth dispatch lower child _ M
(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))
ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Ytu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
assert(Data:Yy dispatch=Yy after).
{ change(Yy(Yl dispatch)=Yy after);rewrite DispatchFrame;exact DepthData. }
pose proof(YbD _ _ _ _ Dispatch)as Dom.
pose proof(QQb.reached_byte_order _ _ _ _ Dispatch)as Byte.
destruct(evaluate_invariants _ _ _ _ Eval)as(DomEnd&_&ByteEnd&_).
enough(DispatchResult:Yaw ended/\target_step sys dispatch ended bs tx arr).
{ apply(Keep finish Journal).
- change(memaddrs(Yl finish)=memaddrs after);rewrite End;exact(eq_trans DomEnd Dom).
- change(be(Yl finish)=be after);rewrite End;exact(eq_trans ByteEnd Byte).
- exact(Yce ended finish End(proj1 DispatchResult)).
- intros owner Ptr.
pose proof(proj1(StartRows owner Ptr))as TsAfter.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in TsAfter;injection TsAfter as<-.
refine(target_step_frame sys after ended finish bs tx arr End
(target_step_trans sys after dispatch ended bs tx arr _(proj2 DispatchResult))).
split;[exact(unchanged_account_snapshot after dispatch bs tx(f_equal fst Data)Dom Byte)|].
intros _ q _ b0 len x _ _;exact(f_equal(fun m=>m x)(f_equal fst Data:memory dispatch=memory after)). }
refine(history_dispatch_links input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime _(YG3 after dispatch Data Dom Byte Live)).
intros ptr Read;unfold Yj in Read,TargetAtChild;rewrite(f_equal fst Data:memory dispatch=memory after),TargetAtChild in Read;injection Read as<-.
destruct(YeHA input ctxt s0 k b sys YaI dispatch pl target lower D Beacon Local Root Target
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P AtDispatch)as(nib&Nib&NLo&Sp&_).
split;[exact(YiOz start sys target M(Yae _ _ _ D)Root Target)|].
split;[exact Sp|intros n0 N0;rewrite Nib in N0;injection N0 as<-;exact NLo].
Qed.
End QcsC.

Module QcsD.
Import Q6f Q2i Qcga QMh QfT QAJ QDJ Q8a Qsl Qaz QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QAB QhV QvL QIP QaR.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm Q9k Q43 QT8 QUz Q3m Qir Qah Qaf Qaa Qaj QQ Qbb QY Qvw Qkj QaQ Qbd Q9p QCh QeW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcgb Qch7 Qch8 QchA Qch9 Qdf Qww Qjz Qx5 QzK Qvo QqK.

Import QK1 QchB.

Import QrN Qah QeG QAy Q6m Qbi Qac.

Import Q9X Q3c Q2r Qaz.

Import QchI QchN QAb QnQ.

Import QchO QchR Qch6.

Import QchS QchT QchU QcJ Qb9 Qcj.

Import QchW Qcha QcZw QzO QH7 QWT QfT QiC Qb7a QDR.


Import Qchd Qche Qchc Qchb Qchf Qcdw Qboy QchQ Qc8M Qsl QRV Q8v QchV Qa5 QeH Qb6 Q6K Q2o QwD.


Import QpL Qic Qcc Qq8 Qvw QgE QEJ QOw Q5x QXi Q5S Qchh Qoi QlG QmL.

Theorem YjHJ(sys before b:S)p bs pl rows n bo arr tx world prev dir:
code sys=Yi ->reached body sys p before ->Yl b=Yl before ->
Yo sys tx ->YHd sys bs pl rows n bo arr ->
YaC sys world prev ->FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->Yh8 sys(YcW(YhV sys)) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)<=w2n arr+128 ->
Yyk sys sys before bs tx arr ->
YLj sys b.
Proof.
intros C At Frame Ptr
(h&log&buf&items&ix&H&_&_&_&_&_&Rows&Group&_&_&Name&_&Floor&Ready&Away&_)
Cache DirName Seed Low Key Words.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Clear:target_clear sys bs tx arr ix).
{ assert(Span:forall d m,YZ ix d m ->w2n arr+128<=w2n d/\24<=m/\w2n d+m<=w2n tx).
{ intros d m J;destruct(YIt sys tx ix d m(YaQ sys tx ix Ready)J)as(A&W&E);lia. }
split;[intros d m J;specialize(Span d m J);lia|].
split.
- intros c k d m(-> & ->)J;left;unfold Yc6;specialize(Span d m J);lia.
- split.
+exists world,prev;split;[exact Cache|].
intros c k d m I J.
destruct(Seed tx dir Ptr DirName)as(top&ps&rs&zs& (Top&_) &_&IndexReads&_).
unfold Yo in Top;rewrite Ptr in Top;injection Top as<-.
destruct(proj2(IndexReads ix Name Ready d m J)world prev Cache c k I);[now right|now left].
+intros u Snap hp old O Fresh r I c k d m Part J.
destruct(N.lt_ge_cases(w2n c)(w2n tx))as[Early|Late].
*destruct(Y6z sys u bs tx tx items Rows
(fun v In=>proj1(proj1 Group v In))Snap hp old O Fresh r I c k Part Early)as(v&In&E).
exact(Away c k d m(or_intror(or_intror(ex_intro _ v(conj In E))))J).
*right;specialize(Span d m J);lia. }
intros top ac Top A N.
destruct system_account_index_name as(Closed&Check).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before),
(proj2(Yak _ _ Closed _ _ _ _ C Check At)),Name in N;injection N as Same.
assert(Word:forall i,i<=80 ->Yj b(Yx ix)i=Yj sys(Yx ix)i).
{ intros i Bound;unfold Yj.
assert(Seg:YZ ix(Yx ix)88)by(left;auto).
pose proof(proj2(Yda sys tx ix _ _ Ready Seg))as End.
rewrite(f_equal(fun z=>memory z((Yx ix+n2w i)%w))Frame:
memory b((Yx ix+n2w i)%w)=memory before((Yx ix+n2w i)%w)).
apply(Words ix Clear _ _ Seg Floor).
unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Eq:YBH b(Yx ix)=ix).
{ rewrite<-(YqK sys tx ix(YaQ sys tx ix Ready))at 2.
unfold YBH,YNP;now rewrite !Word by lia. }
rewrite Same,(YqK b top ac(YaQ b top ac A))in Eq;subst ac.
exists tx;auto.
Qed.
End QcsD.

Module QcsE.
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
Import Qb5 QAy QeG QT Qah QeR QbR Qfe Qev Qai Qaf QJ Qac QqU QN QG QTl Qlr.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qcgg.

Local Example directory_checks:
keeps_key(strlit "bal_accounts")Yhh YaV=true/\
keeps_key YbA Yhh YaV=true/\
keeps_key(strlit "bal_accounts")Yhh body=true/\
keeps_key(Yag true)Yhh YaV=true/\
forallb(Qah.entry_ok(Yag true)Yhh)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma Y7r input ctxt s0 k beacon sys lower p head dir buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV beacon ->
reached YaV beacon body sys ->
reached QG.entry_call start body sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys p head ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->w2n dir<=w2n buf/\
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YczA input ctxt s0 k sys lower D Root Cut U P)
as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&Site&Frame&_&_&_&_&_&_&
tab&key&hp&_&_&_&_&Key&Init).
cbn[initialized_builder_tables YvL builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
assert(b=beacon)by exact(YfG start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yl first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yl first))YbA=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yl first))(Yag true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A&B&S&K&Closed).
rewrite(proj2(Yak _ _(proj1 accounts_key_preserved)_ _ _ _(YP _ _ C _ _ Root)S Path))in Name.
pose proof(YP _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yak _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yak _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)YbA=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as<-;rewrite Buf in Key;injection Key as<-.
split;[lia|intros ix Ix].
rewrite(proj2(Yak _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yag true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as<-;lia.
Qed.
End QcsE.

Module QcsF.
Import QuI Quv Qut Qur QkO Q2r Q2i Qcgb QfT QmQ Qcgc QDJ Qcgd Q8v Qcai QlG QmL Qjz QAJ Qee Qayw QaQ Qcge Q5S Qa4 Q6K QaR Qiv QdA Qj1 QkK QbB Qb6 Qsl Qkj Qas QcYy Qcgf QcbQ QcbP QcbF QcbG Qab QcTe Qdr QAb QY QAB QhV Qv3 Qc8e Q2Y.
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
Import Qcj QNG Q6L Qcgg Q49 QaA QcM Qpf Qb5 QbR QeG Qar Qb8 QT QU QdC Qcc Qdq Qau QbG Qan QZ Qbe QaF Qaj QaM Qev QxP QCA Qca QQ QbT QaL Qa8 QcB Qcm QTt Qai Qcu Qeh Qaf QJ Qac QqU QeW Qcgh Qcgi Q5x QMh QMY QGv Qch6 QlD QCh QdD Qj1 QkC QkK QcJ QcW Qcf Qb7 Qfc Qcy Qaa QN Qaq Qas QG Qba Qaz Q9Y QrN QTl QfP Qco QcGy QbO Qad Qlr Qct Qtc Qcnj Q2j Qcom.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Import QVY QchI QK1 QRV Q3c QuM Qq8 Qfy QBE Qb6.

Import QchQ QchW QchX Qc8e QcO.

Import Qchb QchR QchU QchO Qsl QzK Qch6 QlG QmL QzO Qad Qchi Qchh QTu QCM QfJ Qg6 Qoi QMF Qt2 Qcms Qcnh Qcni Qcs7 QcoQ QcoR QcoS Qcs8 QcsC Qic QpL QgE QOw QEJ QcsD QaY Qbx QbV Qb5 QbC Qb5h QhQ QmF QiI Qchf QcsE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 
Theorem YjHK input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->
reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->
YEt sys ->
Yb1 start high ->YcG sys bs ->
Yh8 sys(YcW(YhV sys)) ->
(forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->forall w q,YaC sys w q ->YiV bs key q) ->
YQF sys bs arr ->
Yj41 sys bs arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YC0 input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqe input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJh start sys bs arr Map(Qau.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycu _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(YipT input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&
Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(YipW input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Yci sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5i head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yca x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YRI start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7r input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yiww _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&
LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtS sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhcG sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbA=Some(ValWord buf)).
{ rewrite(YVn sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgS pl bo a ->YfM region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfM;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBG sys bs tx arr owns).
pose proof(Y3L sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YBM head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb5 20 owns q ->Yb5 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym5 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbM bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjHH input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal
(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
YGD bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(YGF bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal
(YGE bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(YGC bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y66 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)
as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Yci sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YipR tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Yyk sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached Ybo before YbN b ->Yl b=Yl before ->
Yii1 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\
forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,YnM last hp0 oldDir registry regions oldX c0 l0 ->YU p0 k0 c0 l0) ->
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(Yiz9 sys before b last prior Yfc bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev
hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia)
(YP _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjHI sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0 oldDir prev oldPacket registry regions records zones oldX
(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear
(YjHJ sys before b Yfc bs pl rows n bo arr tx v prev dSys
(YP _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)
ltac:(change(Ybz(Yl b)msg);now rewrite Frame)
(proj2(Yf9 before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj(proj1(YirC sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first
reservation stop(YnM last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))
PacketBefore))))as remaining.
pose proof(YirD sys x tailfin before b Yfc Yca
bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBt(YnM last hp0 oldDir registry regions oldX))protected
HP(YP _ _(proj1 Map)_ _ Root)Seen
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At
(Yn _ _ _ _ _ _ Head(Yck head x PrefixX))))
Frame ThroughWords
ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);
exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));
pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);
intros c len Piece d k0 Part;
exact(proj2(proj2(proj2(Y8e oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))
c len(Cov c len Piece)))
ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source
(YdZ sys before b bs tx Frame(Yci sys tailfin before bs tx DriverRows Pub))
ltac:(refine(YhD tailfin b tx TxFields _);
intros spec In;pose proof(YMT spec In)as Small;
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec));
rewrite Frame;unfold Yj;
refine(proj2(proj2 Published)tx 72 _ _ _);
[left;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])
AtArea
ltac:(intros ix KeyI ReadyI;
pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);
exact(Yj2a last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf
Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))
Limits Room remaining)as obligations.
exact(Yiqr sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0(YBt(YnM last hp0 oldDir registry regions oldX))registry regions(Yj2Y last sys prior bs arr prev hp0 oldDir oldPacket registry regions
records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YYf z0 sys bs tx h0 previous RowsZ ReadyZ Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(YizD input ctxt s0 k sys out before mark bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first lower nib tailfin prev v
z0 h0 previous peers oldOwn oldTx
D Base Out To Seen Output Inc Cache KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)KB Nibble L ltac:(lia)ltac:(lia)ltac:(lia)BufEnd Align U P BoArr BufStart CatalogFloor ltac:(lia)ltac:(lia)Size
Entry Bands Layout Source Limits Published Iterator OldCache Move Limit OldIndex PLName Fit BufKey ltac:(rewrite Run;exact Cut)Nib Sponge ltac:(lia)Words
Top Low88 More H0(Inners tx H0)Dom0 Byte0 ZSys(Yci sys tailfin before bs tx DriverRows Pub))
as(hm&Hm&Refresh).
- intros c l a(q&Iq&Wq&Rq&Tq&Seg)Inside.
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&_).
destruct(Parts c l Seg)as(HighC&_&_).
pose proof(YSl z0 sys h0 oldOwn bs oldTx arr previous peers tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq)as ClearQ.
exact(eq_trans(ThroughWords q ClearQ c l Seg HighC a Inside)(Kept q(in_or_app _ _ _(or_intror Iq))Rq c l a Seg Inside)).
- intros c l(q&Iq&Wq&Rq&Tq&Seg).
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&Index).
destruct(Parts c l Seg)as(_&BufLow&SeedC).
split;[exact BufLow|split;[exact(BuilderBound(YiJ c l)SeedC)|]].
intros hh ix Ptr0 Name0 Ready0 p l0 Piece.
destruct(Index hh ix Ptr0 Name0 Ready0 p l0 c l Piece Seg)as[Z|Z];[now right|now left].
- intros b final Site Frame Eval;split.
2:{ split.
2:{ split.
- refine(YhD tailfin b tx TxFields _).
intros spec In;pose proof(YMT spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YZR sys b bs tx arr _ _ RegistryB Arr
(YdZ sys before b bs tx Frame
(Yci sys tailfin before bs tx DriverRows Pub))). }
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Path Site)Run Eval)).
- intros b q c len Eq Clear0 Seg.
destruct Source as(_&Db&Bb&WriteB&KeysB).
exact(YipQ x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop
(fun p k=>exists r,target_clear sys bs tx arr r/\YZ r p k)c len
(proj1(proj1(proj1 LiveX)))PassX Db Bb WriteB KeysB Eq Room Size(ex_intro _ q(conj Clear0 Seg))).
- exists before,mark,reservation,hm.
exact(conj Seen(conj Output(conj Inc(conj Hm Refresh)))).
Qed.
End QcsF.

Module QcsG.
Import QTu QrH QcZs Qcah Q6Q Qp7 Qkt Qvd Qr3 QaV QuN QrT Qb9 Qcai QlG Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QH7 QBE QuM Q5x QeG Qq8 QnJ.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qb6 Qfn Q8T QbV Qar Qb8 QT QU QdC Qcc QkA Qan Qbe QaF Qaj QbB Qa4 QQ QaL Qcm Qab Qai Qcu Qeh QJ Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qb7 Qfc Qcy Qaa QaR QN QhQ QG Qba Qaz QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QaX QcTV QvL QfT Qae Qcba QcbX QcbY QcbZ QdV Qas QlD QYs QmF QdA Qcbc Qcc0 Qm7 QYt QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcx Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Qad Q84 Qg6.
Open Scope N_scope.
Import Qoi QmL QcTT QlG Qca3.
Local Opaque evaluate Yi guestAst.

Import QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM.

Import Q77 QiI QiC Qmq QFF QZ QaR Qac Qad QQ.

Import Qcgs Qcgt Qch2 Qch5 Qkj Qsl Qoi Qch6 QTu Qcs0 Qcs1 Qcs2 Qcs5 Qcs6.

Import Qcs7 Qgd QcC0 Qcgq.
Open Scope N_scope.

Theorem YjHL input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):
let bytes:=w2n stop-w2n reservation in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
let Live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycj x in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
Yb1 start high ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
(forall x,reached driver head Yca x ->Ybt x log) ->
Yi4 head msg owns ->
(Yne(Yc4 head) ->YoI head bs msg(Yc4 head)) ->
(forall ev,YF head ev ->Ybg head ev msg) ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->
Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym5 owns head ->
Yh8 sys(YcW(YhV sys)) ->
(forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->
forall w q,YaC sys w q ->YiV bs key q) ->
(forall q,target_clear sys bs tx arr q ->forall b len,YZ q b len ->owns b len) ->
(forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->
let WideLive:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yaw x) /\Ycj x in
WideLive head ->Ye3 dir(w2n arr+128) (w2n tx)wide head ->
YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->
w2n(YE bs)+64<=w2n log ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before ->
Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->
exists tailfin x,
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
QbB.driver_prefix head x/\Yao Yar x=true/\lower<clock x/\
live_history Live head x/\YlK x dir/\
Y3M bs arr tx msg fence first dir x/\(Yb6 x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YJs x tailfin tx/\YbY tailfin tx) /\Live x/\
Yyk sys head x bs tx arr) /\
YkB before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->Ym8 bs arr tx reservation q/\YiV bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpA tx prev q) /\
w2n msg+176<=w2n reservation/\
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\
Yrv tailfin before tx reservation/\
YsX(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\
Ybz before msg/\
Yl8 before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\
YlK before dir/\Yps before dir tx/\
(forall area,Yh8 sys(YcW area) ->YdQ x dir area) /\
(forall area,Yh8 sys(YcW area) ->YdQ before dir area) /\
YcG before bs.
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycu _ _ _ U0 P0)as(U&P).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yijc input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first
D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low)
(Yn _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbM bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Ygm start driver head).
{ exists out;exact(conj Out(Yn _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yh8 sys(YcW bound) ->
YdQ head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yipi head dir bound tx(proj1(YiOw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head
ltac:(intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdQ head dir(YcW(YhV sys)tx) /\(forall m,Ya after(strlit "msg")m ->Ybz head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YiOw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
(YhV sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YiOs head dir tx _ Area)as Seed.
destruct(Yiet input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)
as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yo sys hp ->YbU sys hp w q ->YiV bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yo in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhdD sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,
Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(Yibr head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base
(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QdV.Yeo head hp dir parts records zones b len \/
Qas.YZ index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycj x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Ye3 dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yibt head(w2n tx)owns).
pose proof(YhdB sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yibv head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yibu head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yb5 20 base q ->Yb5 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yi4 head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Ym5 owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YPx input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
Yqx).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXp input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygm start Qcx.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHj input ctxt s0 k high Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YigM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head high Mhead Own Room Bound Geo Setters)as Pending.
 
assert(ReadParts:forall cut,high<=cut ->Ykb head cut Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a cut ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a(cut+1) ->Ygj sel a) ->
(forall a,reached driver head Ybv a ->Ybt a log ->
YEQ a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv) /\
Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YD QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycu _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:Yb1 start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
Yqx).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybv a ->Ybt a log ->
YEQ a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv).
{ intros a Here Names.
refine(YHj input ctxt s0 k cut Ybv a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))
Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->
YXo Qcx.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qau.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(Yi0A bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Ye3 dir(w2n arr+128) (w2n tx)owns a).
{ exact(YOc a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(Yidb bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Yipg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(YieP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE=>
YigO bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YiqH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(Qau.Yae _ _ _ D)
ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YB in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YA4 Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)
x Past OnX ltac:(lia)). }
destruct(YigK bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending
(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>
let Read:=YA4 Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead
(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(YlD _ _ _ _ O)))))))x Hist On ltac:(lia)in
conj(YOc x dir(w2n arr+128) (w2n tx)sel owns Incl Read)
(ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(YS6 _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(Yiay bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O)))as Step.
destruct(Yiaw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<clock x ->
Yyk sys head x bs tx arr) /\
Yic0 Live head dir(w2n tx)high(w2n arr+128)sel/\
(forall x,live_history Live head x ->Yao Yar x=true ->lower<clock x ->
Ye3 dir(w2n arr+128) (w2n tx)sel x) /\
Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)
as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya7 head ht tx item originItem(YaQ _ _ _ Ri)
(YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:Yiau bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Ynv _ _ _ _ pre a Same
(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)
pre Hist On ltac:(lia))). }
assert(Residual:YiVd bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(Yiav bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal
(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q2A.Yiiu bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(YAg pre a dir _ Frame
(Y4S _ _ _ _ _(YA4 Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yiiv bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiVe input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:Ykb head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yej x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y0o bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) /\Yyk sys head x bs tx arr/\YQt x dir tx(dimword 64) /\YlK x dir/\Y3M bs arr tx msg fence first dir x/\
(forall bound,Yh8 sys(YcW bound) ->YdQ x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yao Yar x=true ->high+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a high ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1)) ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:Ygj sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yo in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(Yic2 Live head dir tx high(w2n arr+128)sel Mhead Selected
(Yic1 head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YicY Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdD Live head a high)by(exists a;exact(conj(YS6 Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yipj Live head dir bound(w2n tx)high(w2n arr+128)sel
Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yej x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjHG input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)
as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YF3 sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yej y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(Yiaq input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yiip bs pl rows n bo arr tx log buf msg fence first head lower Live start
Mhead Actions Heads Every)as NonLog.
pose proof(Yiij bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter
ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)
ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi)))
(fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yiih bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yiif bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(Yii7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head lower Mhead Readers)as Steps.
pose proof(Yen7 Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Yci head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaO _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&FinalLinks).
pose proof(YiqI final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
(YQ _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:Ybz before msg).
{ assert(Continue:Yipm head msg high).
{ refine(Yipr bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (YlD _ _ _(high+1)Past0)).
- refine(YiqC bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D U P Site Bound Geo Sub
(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun z OriginZ=>StorageExit z(YlD _ _ _ high OriginZ))
(N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter
(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yipp final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
SourcePub End0 Room Size _).
refine(Yipo head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live
Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yh8 sys(YcW area) ->YdQ before dir area)
by(exact(fun area S=>MoveBound area(AtBound area S))).
assert(LinkBefore:YcG before bs).
{ assert(TailLinks:Yaw tf).
{ exact(Yce final0 tf End0 FinalLinks). }
pose proof SourcePub as(RtT&DomT&ByteT&WriteT&KeysT).
pose proof RtT as(ht&_&_&_&_&_&_&_&_&_&_&_&BsT&TsT&_).
refine(Yhhv tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
RtT _ BufEnd Room Size DomT ByteT WriteT KeysT _).
- change(w2n YG)with 2701132496 in Sponge;lia.
- exact(proj2(proj2(TailLinks bs tx BsT TsT))). }
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound(conj AtBuilder LinkBefore))))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yiiq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L)
(fun addr Seed0=>YiiG bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
head lower Live input ctxt s0 k D M Site Digit Low Before After
(YiiI bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z)
(YiiL bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiO bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query
(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L))))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiV bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query
(fun z L=>proj1(Tables z L))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiia bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))
Heads Every(fun _ z=>z)
(Yiid bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
Query Light(fun z L=>proj1(Tables z L))
Heads Every(fun _ z=>z)
(Yiin bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables
Heads Every(fun _ z=>z)
(Yiio bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)
head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End QcsG.

Module QcsH.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QT Q1X QU QbG Qjd Qan QQ Qab Q6z QdA QJ QaV Q2g QcZM QvV QcJ QcGB Qaa QN QHJ QG Qad Qct Qae Qaq.
Open Scope N_scope.

Import alignment.
Import QcZN.


Local Opaque evaluate Yi guestAst.

Theorem history_set_code_word {F}(start en:state 64 F)lower root
(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
w2n YG<=w2n watch ->(exists b n,protected b n/\YB b n watch) ->
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->
YidM root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->
YidJ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yqu x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
exact(YidN root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))Sponge Floor Arr ltac:(lia)ltac:(destruct Before as(b&l&O&C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
Qed.
End QcsH.

Module QcsI.
 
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
Import QaA QgG Qgd QgZ Qar QY QT QSg QdC QbG QdI QZ QQ QXM Qab QaV Qac QCo Q3J QvV Q3U QcJ Q3x QiI QXE Qaq Qaz QaQ Qad Qbp QaW QB9 Qct QbKq QbLW QaR QiD Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n bo ->
forall watch,((exists region size,owns region size/\YB region size watch/\w2n bo<=w2n region) \/
scratchStart<=w2n watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgG.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
assert(Above:w2n bo<=w2n watch).
{ destruct Watch as[(region&size&_& (LoW&_) &L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhpr en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yce s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhpv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YidQ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(YfuE en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjp u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhpu u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMA u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YW7 en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YidP u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(YfuF en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End QcsI.

Module QcsJ.
 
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
Import QaA Qgd Qar QT QFr QEP QU QdC QbG QQ Qab QdA QJ QaV QCo Q12 QcJ QiI QYR QJ5 Qad Qbp QaW QB9 Qct Qaq Qac QbKq QbLW QaR QiD Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
forall watch,((exists region size,owns region size/\YB region size watch/\w2n bo<=w2n region) \/
scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v/\Yaw v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yaw s) /\memory s watch=memory en watch).
refine(YZx en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyE en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx1 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym3 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YidO u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YW8 tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YW8;cbn[List.In];tauto)
ltac:(unfold YW8;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region&size&Held&Piece&Above)|High].
*rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_&JB&BA&_);destruct Piece;lia].
*destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfsG en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept).
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QcsJ.

Module QcsK.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QU QdC QbG Qjd QQ Qab QbLC QdA QJ QaV QcZN QCo Q12 QcGI QcJ QiI Qaa QN Qaq Qbp QaW Qct.
Open Scope N_scope.

Import alignment.
Import QcZO QcsH.
Local Opaque evaluate Yi guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).


Lemma history_code_updates:
mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n bo<=w2n b ->YB b l watch ->
QcZO.YXo root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
YidM root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfsm site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yty x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidO x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(_&JB&BA&_);destruct Cell;lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End QcsK.

Module QcsL.
 
Import Qwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QU QdC QbG Qjd Qan Qaj QQ QcI Qab Qai QbLC QdA QJ QaV QWr QXh QcbV QCo Q12 QcGI QcJ QiI QcG7 Qh4 QcGA Qaa QHJ QG Qad QaW Qd0 Qct Qae QDn Q35 Q3V Qaz QnS.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Import QcZP QcZQ Qcc1 Qaq QN QcZO QcZN QcsI QcsJ QcsK.
Local Opaque evaluate Yi guestAst.

Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->Ygm start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->YB region size watch ->
w2n bo<=w2n region ->
YXo root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo0 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymb root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygm start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiV3 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y98 _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(Yij8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))
ltac:(intros q ->;destruct Geo as(GA&GB&_);destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End QcsL.

Module QcsM.
 
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.
Import QcZO QcZN QcsH QcsK QcsL.

Local Opaque evaluate Yi guestAst.

Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->Ybt en log ->
YUG root ->Ygm start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->
YXQ bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->
Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->
Yaw x ->
Yb6 x y bs tx msg fence first/\
forall more,Y7 x bs tx msg fence first more ->
forall b l watch,more b l ->w2n bo<=w2n b ->YB b l watch ->
memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof Geo as(GeoA&GeoB&GeoC&GeoD&GeoE).
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);
pose proof(Yqu x bs tx msg fence first protected more Rx Tgt)as Tables;
assert(Sub:forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)
by(intros b size O;left;exact(Protect b size O)).
- pose proof(YHj input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Sub KeyArr Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(Yd0 y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
M(Qau.Yae _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch
Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded
D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room
b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End QcsM.

Module QcsN.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR QlD Qxh QcUt.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Lemma older_read_keep(x y:state 64 F)hp:
L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yz ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yo in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.

Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).

Lemma read_keep_same(x y a b:state 64 F):
Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(Yt1 a x h dir parts records zones(eq_sym E)Dir)|].
change(Y4J(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.

Definition history_observed_step(s:state 64 F)lower:=
forall x y,QbB.driver_prefix s x ->live_history L s x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.

Theorem history_observed_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Yf9 x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeQ _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTN driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdD L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcQ(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin
(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Ynv dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjJ(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeJ a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(Ynv dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwL L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjJ(dec_clock pre)out pc)out eq_refl Next)
(Ynv dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
 
Theorem history_reads_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->Yic0 L s dir(w2n tx)lower(w2n bo)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)
as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.

Theorem history_observed_prefix(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->Limit s ->
forall x,live_history L s x ->Yao Yar x=true ->lower<clock x ->
forall b len,sel b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->
forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YA4 L s dir(w2n tx)lower(w2n bo)sel M Seed
(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)
as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End QcsN.

Module QcsO.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR.
Import SourceSemantics.
Import HostMemory.
Import QcbX QbA Qd7 QdC QTS QbUq QbUv QiF QG QhQ QgG QgZ Qah Qa9 QayU QEe Qaz Qby QbDb Qfg QlD Qxh QcUt QcsN.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).


Lemma band_read_keep(x y:state 64 F):
L x ->Limit x ->w2n bo<=floor ->
(forall a,w2n bo<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->YHk(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).


Theorem history_reads_from_writers input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->
YhA start pl ->w2n pl<=w2n bo ->w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykf op))as[Ar|Ar].
{ destruct(YgLY input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLO start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)
as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgCu a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YJZ input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[unfold YSv;lia|lia].
Qed.
End History.
End QcsO.

Module QcsP.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR.
Import SourceSemantics.
Import HostMemory.
Import QcbX QbA Qd7 QdC QTS QbUq QbUv QiF QG QhQ.
Import QcbY QcVh Qi4 QfY Qdg Qov BBCopy Qlx Qjf Qai Qan QaF Qaj QiR.
Import Qe7 QcKz QcL0 QbNn QY QbAY QZ QbY Qzg QrS QHC Qb3 Qau QbP QbM Qav Qcz Qet QbS5 QlD Qxh QcUt QcsN QcsO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).



 
Theorem history_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n YG<=w2n bo ->w2n bo<=floor ->
Ykb head lower L ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_mutation_sites head lower ->
history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfw))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)YmX))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YLX(Yl a)ev rec l)by(rewrite Eq;exact(Yg1G pre ev rec tail l Fr Inv)).
pose proof(Yi2o pre a ev msg rec l(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YGa start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymq start pre Yca lower M(Yae guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YF0 a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YLX a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2l start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGa start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVb input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End QcsP.

Module QcsQ.
 
Import QaR.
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qar QU QdC QdV Qb3 QaJ QaX Qbe QaC Qa4 QaL QbP Qcu Qcg QJ Qac QfT QcbZ QYs Qmq Qjf Qiv QcJg QcVR QcJ QiI Qaa QN Qaq Qas QG Qaz Qad Qct Qae QlD Qfn Qxh QcUt QcsP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Lemma history_journal_words a b:
Y7 a bs tx msg fence first sel ->
Limit a ->
w2n(YE bs)+64<=w2n bo ->w2n log+YJ<=w2n bo ->
(forall x,w2n bo<=w2n x ->w2n x+8<=w2n tx ->
journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)Key End Words.
assert(Max:w2n hp<=w2n Yz).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.

Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->Keep a b).

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_table_sites head lower ->
history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End QcsQ.

Module QcsR.
 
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
Import HostMemory.
Import QhB Qd1 QU QdC QdV QwA Qh0 QaX QQ QJ QfT QcZl QlD Qia Qpk QN Qaq Qas Qad Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
(forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->
Ye3 dir(w2n bo) (w2n tx)sel a ->
exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
Yqw a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n bo<=w2n base/\w2n base+len<=w2n tx) ->
forall p,YB base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yevo a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yo in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YNS _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YieA a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(destruct Bounds as(_&JB&_);assert(88<=QaC.YJ)by(vm_compute;discriminate);lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End QcsR.

Module QcsS.
 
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qef Qar QY QU QdC QdV Qb3 Qan QaJ QaX Qbe QbY QaF QoH Qa4 QaL QbP Qai Qcu Qcg QJ Qac Qag QfT QlD Qcba Qcbb Qmq Qjf Qiv QRv Qmh Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qba Qaz Qad Qct Qae Qxh QcUt QcsQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b).

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
w2n YG<=w2n bs ->Yi4 head msg owns ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_after_self head lower ->
history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16).
{ intros ev Active;destruct(Yesq a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybi a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybi,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(YvE a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix
(YfT bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End QcsS.

Module QcsT.
 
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qar QU QdC QdV Qb3 Qet QaJ QaX Qbe QbY QaF QoH Qa4 QaL QbP Qkz Qai Qcu QqG Qcg QJ Qac Qag Qcbk QfT QlD Qcbc Qmq Qjf Qiv QlZ QcJ QiI Qaa QN Qaq Qas QG Qba Qad Qct Qae QwN Qaz.
Import Qov BBCopy QbM.
Import Qcbn Qm7 Qia Qcby Qru Qef Qmh Qj1 QkC QaA QaR QaC QRv QxL Qaj Qfn Qcbz Qd1 QhB Qh0 Qab QQ Qap Qxh Qe4 QcsR QcsS.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->
w2n op<>85 ->Keep a b).

Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=Yi ->Ykb head lower L ->YqB start(lower+1) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall a,YdD L head a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,YdD L head a(lower+1) ->Ygj sel a) ->
history_after_account head lower ->
history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdD L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames
(path_mapped _ _ _ _(conj CodeStart(Qaj.YR _ _ _ D)) (Yn _ _ _ _ _ _ Root At))
(proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85/\forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YwT(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(Yii3 start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd8 a).
{ intro Code;exact(proj1(YGa start a pre CodeStart
(Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdD L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfT bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage
(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge
(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)
c len addr Own ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy4 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdD L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes
owns R c len addr(Incl c len Own)Own ltac:(lia)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QcsT.

Module QcsU.
 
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
Import HostMemory.
Import Qe7 QfY Qdg QdV Qb3 QaJ Qbe Qap QaF QoH QjT Qa4 QaL Qcu QJ Qag Qcc0 QfT Qxh QlD Qmq Qiv Qe4 QcJ QN Qaq Qas QG Qba Qad Qct Qae QcsT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->List.In(w2n op)YnS ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->0<Ybi a ev 16) ->
(forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yvt a ev rec) ->
Keep a b.

Lemma history_last_writers start head lower:
reached QG.entry_call start driver head ->YqB start(lower+1) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->YbR start x) ->
history_launch_words head lower ->history_destruct_words head lower ->
history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yii3 start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold Yfw in Writer;unfold YmX in NotLog;unfold YnS.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End QcsU.

Module QcsV.
 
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
Import HostMemory.
Import QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae Qe7 QoH QaJ QQ Qxh Quq Qus Qau Qaj Qccb Qab Qba QcsU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_paid_creation_words head lower ->
history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold YnS in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a lower M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QcsV.

Module QcsW.
 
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
Import HostMemory.
Import Qgd Quq Qxg QfY Qef Qdg Qar QT QdC Qus QdV Qau Qb3 QaJ QaX Qbe Qap QbY QaF Qf5 QbM Qaj QoH Qa4 QQ QaL QbP Qjo Qkz Qai QaE Qcu Qcg QJ Qac Qag QfT Qxh Qcck Qccc QlD Qmq Qjf Qiv Qe4 Qmh QdD Qj1 QkC QcJ QiI Qaa QN Qaq QjM QdF Qas QG Qat Qba Qaz Qad QnI Qct Qav Qae Qccl QcsV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words head lower ->
history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a(lower+1)M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(YijT start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(YfT bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End History.
End QcsW.

Module QcsX.
 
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
Import HostMemory.
Import Quq Qxg QfY Qdg QT Qus Qau QaJ QaX Qap Qf5 Qaj QoH QQ Qjo QaE Qxh Qcck Qccc Qe4 QdD QjM QdF Qat Qba Qav QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae Qccl Qcd1 Qk0 Qjj QcOP QwE Qmc QY Qly QtX QcA Qcd2 QcsU QcsV QcsW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Theorem history_creation_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a(lower+1)M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_&Cr&Warm&_).
pose proof(Yijb input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)
D R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout
(YfT bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YxN a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybp|exact Ra].
Qed.
End History.
End QcsX.

Module QcsY.
 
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
Import HostMemory.
Import QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae QcsU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Theorem history_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD L head a(lower+1) ->Ygj sel a) ->
history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yia start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yip pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfT bs tx msg fence first pre a ev Eq Target)
Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa H BufA Res(Ysy pre a bs tx msg fence first ev Eq Log)
(Yyo pre a msg Eq Pack)(YAN pre a bs tx msg fence first Eq Owned)Storage
(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>or_introl(proj2(Sizes p len0 Q)))Own WordIn ltac:(lia)).
Qed.
End History.
End QcsY.

Module QcsZ.
 
Import Qa4 Qdg QbB Qbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qgd Qar QhB Qd1 QU QdC QbG Qcx Qh0 Qxs QaX QaU QQ QaL Qab Qcu QJ Qac QcZ7 QcZ6 QcZ9 QcYp QcYq QlD Qmq Qp7 Qia QdD QcJ QiI QN Qaq Qct Qra QcZA QcK6 QbI QbF Qaa QcZD QcZB QcZE QMf QcZF QOu Qb8j QG QaF QcZG Qao Qa2 Qaz QcZH QOz Qap QcZI.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.



Local Abbreviation Yid7:=(QcZI.Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation Yid8:=(QcZI.Yid8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a lower ->
L a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->G ep ->
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
Yi06 en bs tx msg fence first ->Yid7 en lower/\
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->
Yid8 en lower p.

 
Definition covered_finish_inputs(start s:state 64 F)lower sel:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
Ye3 dir(w2n bo) (w2n tx)sel a ->
(exists pre,QbB.driver_prefix s pre/\Yao Yar pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbR start pre/\
Yi07 pre bs tx msg fence first) /\
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YEQ a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n bo ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs start s lower sel ->
finish_body_words s lower sel ->
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Ye3 dir(w2n bo) (w2n tx)sel a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin(Ga&Sa)Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdD L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames&Head).
pose proof(Y4S _ _ _ _ _ Read)as Keep.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjT a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(YibO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(YibU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Yice bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YB in Cell;lia. }
refine(Yicc ep b p lower(YQ _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Yf9 ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|
exact(Yce ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi08 start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybh a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(Yicg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (YqJ _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yicq bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yicr bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YQ _ _ _ _ Epi Ma)Bounds Seed0
(YfgA ep site call eq_refl(@Yid2 F ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi02 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfL ep Path(Publish a At Names))as All.
refine(Yicm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YQ _ _ _ _ Epi Ma)HereEn(YqJ _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(pose proof Bounds as(_&JB&_);assert(88<=QaC.YJ)by(vm_compute;discriminate);lia)
(Sizes base len Pick)High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(Yid3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YB in Cell;lia) (YqJ _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(Yid4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx(Incl base len Pick)Cell Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*exact(Yid6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold YB in Cell;lia)Enter Eval End Other Reg).
Qed.
End Driver.
End QcsZ.

Module Qcsa.
 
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG.

Import Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS Q6Q QcZO QcsH QcsK QcsZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Local Abbreviation YjI:=(Q6Q.YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation Yqx:=Q6Q.Yqx.
Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=
Yb6 u v bs tx msg fence first/\
forall more,Y7 u bs tx msg fence first more ->
forall b l watch,more b l ->w2n bo<=w2n b ->YB b l watch ->
memory v watch=memory u watch.


Lemma history_finish_from_creation start s lower sel:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbM bs tx log bo arr floor ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->
YXo Qcx.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
YjI en lower history_setter_heap) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
YjI en lower Yqx) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YidL en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _ Path Here))
Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcx.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))
Sponge Floor Arr _ _ _ _).
- destruct Geo as(GA&GB&_);destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size[Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:YdD L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames&Head).
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qcx.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma Hit)_ Geo
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
ltac:(split;reflexivity)Room base len(Sub _ _(Incl base len Sel))Low Cell _).
+intros q size[Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
base len p Sel Low Top Cell more(fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp&os&fs&ws0&_&_&_&_&Tx&Fence&_).
destruct Cell;lia. }
destruct Origin as(x&Pr&On&Low&Same&Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Same;exact Ma).
pose proof(Yce a x(eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:Yj4 x en).
{ destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On ltac:(lia)ev rec tail(conj A(conj C Spill)))as Head.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(Yoy x a en(Ymx x a Same)
(Yoy a ep en Protected(Ymx ep en Entry))). }
destruct(YYj start x ep en Bank Kind Entry High)
as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage x Hist On ltac:(lia)child rec _ Chain)as Head.
refine(YidI start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry
(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(YgG en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:Ybt a log).
{ pose proof(Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
destruct(Heap en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y04 u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&Gap1&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Qcsa.

Module Qcsb.
 
Import QrH QcZs Qcah Q6Q Qp7 Qkt Qvd Qr3 QaV QuN QrT Qb9 Qcai QlG Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QH7 QBE QuM Q5x QeG Qq8 QnJ.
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
Import QaA Qb6 Q8T QbV Qar Qb8 QT QU QdC Qcc QkA Qan Qbe QaF Qa4 QQ QaL Qcm Qai Qcu Qeh QJ Qfy QeW Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qb7 Qfc Qcy QaR QN QhQ QG Qba Qaz QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QaX QcTV QvL QfT Qae Qcba QcbX QcbY QcbZ QdV Qas QlD QYs QmF QdA Qcbc Qcc0 Qm7 QYt QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcx Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Qad Q84 Qoi QmL QcTT QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM Qab Qaa Qaj QaM QrB QcYW QcQt Qau QcO QbM Qac Qzg QlZ Qpu Q7h QbB QcQ1 QPH Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qar Qb8 QhB QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK Qag QtQ QuG Qov Qjf Qso QqW QuQ Qu8 Qj1 QkC QkK QcJ Qcy QaR QN QhQ QG Qaz Qct QtO Qe4 Qsv Qq6 QrS QrT QoM QLB QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 Qcf Qie QcVE Qtx QZH QeN Qj6 Qix QJ QoR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 Qcx QcZF QbY Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qr3 Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO Qv5 Qv1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q6Q QcsH QcsI QcsJ QcsK QcsL QcsM QcsN QcsO QcsP QcsQ QcsR QcsT QcsS QcsU QcsV QcsW QcsX QcsY QcsZ Qcsa.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycj x.
Let selB:=fun b len=>sel b len \/(b=bo/\len=72).

Theorem YjHM input ctxt s0 k(head:state 64 HostMemory.HostMemory)cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start cut ->reached QG.entry_call start driver head ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->
Ybc start pl ->Ygm start driver head ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->
Ygj selB head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
Ykb head cut Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD Live head a cut ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a(cut+1) ->Ygj sel a) ->
QcZI.covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel ->
Ye3 dir(w2n arr+128) (w2n tx)sel head ->
(forall x,live_history Live head x ->Yao Yar x=true ->cut+1<=clock x ->Ye3 dir(w2n arr+128) (w2n tx)sel x) ->
forall x,live_history Live head x ->Yao Yar x=true ->cut<clock x ->
forall p,YB bo 72 p ->memory x p=memory head p.
Proof.
intros D start Uc Pc Sc Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR ClearHead Incl Sizes
Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof Geo as(GA&GB&GC&GD&GE).
assert(J88:88<=QaC.YJ)by(vm_compute;discriminate).
assert(PL:w2n pl<=w2n arr+128)by lia.
assert(Bound:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(PlBo:w2n pl<=w2n bo)by lia.
assert(SpBo:w2n YG<=w2n bo)by lia.
assert(BoFloor:w2n bo<=floor)by lia.
destruct(Ycu _ _ _ Uc Pc)as(Uplus&Pplus).
assert(OwnBo:owns bo 72)by(apply Sub;left;left;right;right;right;left;left;right;left;auto).
assert(InclB:forall p len,selB p len ->owns p len)by(intros p len[H|[-> ->]];[exact(Incl p len H)|exact OwnBo]).
assert(SizesB:forall p len,selB p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)
by(intros p len[H|[-> ->]];[exact(Sizes p len H)|lia]).
assert(Wide:forall x:state 64 HostMemory.HostMemory,Ye3 dir(w2n arr+128) (w2n tx)sel x ->Ye3 dir(w2n bo) (w2n tx)selB x).
{ intros x(hp&ps&rs&zs&ix&H&F&C);exists hp,ps,rs,zs,ix.
refine(conj H(conj F _));intros b len Q;destruct(C b len Q)as(A&B&E);split;[now left|split;[lia|exact E]]. }
assert(FinishB:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _.
refine(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Ynv _ _ _ _ pre a Same(ReadsAt pre Hist On Tick)). }
assert(HeapWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
Q6Q.YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(Qcsa.history_setter_heap bs bo tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
Q6Q.YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
Q6Q.Yqx).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXp input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(PublishSites:forall a,reached driver head Ybv a ->Ybt a log ->
YEQ a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv).
{ intros a Here Names.
refine(YHj input ctxt s0 k cut Ybv a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub Heads InclB(fun p len S=>proj2(SizesB p len S))
Every(ClearCache selB ClearHead SizesB))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Heads InclB PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
forall b len p,selB b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->
YXo Qcx.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcx.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(InclB b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut selB M(Qau.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every InclB Stored CodeWords HeapWords HighWords)as BodyWords.
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut selB M Site PublishSites(fun p len S=>proj1(proj2(SizesB p len S)))InclB Mhead Room KeyBo SubR Geo Stored FinishB BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D InclB Site KeyBo Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc InclB Site KeyBo Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads InclB(fun p len S=>proj2(SizesB p len S))Stored(ClearCache selB ClearHead SizesB) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D M Uc Pc Site SpBo BoFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D M Site Digit PlBo KeyBo Geo Writers)as Reads.
intros x Past On Time p Cell.
exact(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
head cut Mhead Reads(Wide head Selected)x Past On Time bo 72(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)p Cell).
Qed.
End Head.
End Qcsb.

Module Qcsc.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR QlD Qxh QcUt QuY Qcp0.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Lemma older_read_keep(x y:state 64 F)hp:
L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yz ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&BB&T&Fm&M&End&_).
unfold Yo in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.

Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).

Lemma read_keep_same(x y a b:state 64 F):
Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(Yt1 a x h dir parts records zones(eq_sym E)Dir)|].
change(Y4J(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.

Definition history_observed_step(s:state 64 F)lower:=
forall x y,QbB.driver_prefix s x ->live_history L s x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.

Theorem history_observed_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Yf9 x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeQ _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTN driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdD L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcQ(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin
(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Ynv dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjJ(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeJ a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(Ynv dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwL L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjJ(dec_clock pre)out pc)out eq_refl Next)
(Ynv dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->Limit x) ->
forall x,live_history L s x ->Yao Yar x=true ->lower<clock x ->
forall b len,sel b len ->w2n lo<=w2n b ->w2n b+len<=w2n bs ->
forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Bounds x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(Bounds a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)
as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qcsc.

Module Qcsd.
 
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qir QbmH QbmI QT Qah Qpn QbFS QbGD Qa9 Qbl Qjp Qos Qa1 Qcb QbFU QcT QQ Qab Qaf Qxa QJ QfC QbH QbE QN QqO Qdb Qad Qam Qay Qani QdJ QbxK QbxL QbxH QbxM QaVB QaVf Qk2 Qbk QbyE QhQ Q8O QT7 Qkv Qawt QCG Qau QG Qaa Qaj QbyF QbyD QaJ Qmz QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjHN input ctxt s0 k s kb a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
YLv start a ->w2n kb+128<=w2n a.
Proof.
intros D start Site Key Early.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
destruct(Ya2 _ _ _ _ Reach)as[(Wrong&_)|(q&en&Edge&Tail)];[discriminate Wrong|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
pose proof(Yae guestAst _ s0 D)as Base.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Ycjr HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(YhKx start d Ygn M Base eq_refl At)as(Reach0&Visit&kb0&hdr&hp&First&_).
pose proof(YP _ _(proj1 M)_ _ Reach0)as C0.
pose proof(YP _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
pose proof(proj1(proj2(proj2 evm_startup_checks)))as Stay.
change(FLOOKUP(globals s)Yee=Some(ValWord kb))in Key.
rewrite(proj2(Yak _ _ Stay Yem _ _ s Cs eq_refl From))in Key.
rewrite(proj2(Yak _ _ Stay YnH _ _ _ Cc eq_refl Suffix))in Key.
rewrite(Yap _ _ Stay(Ygn,d)CodeD eq_refl _ _ Run)in Key.
change(FLOOKUP(globals d)Yee=Some(ValWord kb))in Key.
rewrite(proj2(Yak _ _ Stay YDZ _ _ _ C0(proj1(proj2(proj2(proj2 evm_startup_checks))))Visit))in Key.
exact(Early kb Key).
Qed.
End Qcsd.

Module Qcse.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR.
Import SourceSemantics.
Import HostMemory.
Import QcbX QbA Qd7 QdC QTS QbUq QbUv QiF QG QhQ QgG QgZ Qah Qa9 QayU QEe Qaz Qby QbDb Qfg QlD Qxh QcUt.

Import QuY Qcp0 Qcsd QwN Qcsc.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).


Lemma band_read_keep(x y:state 64 F):
L x ->Limit x ->w2n bo<=floor ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->YHk(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).


Theorem history_reads_from_writers input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->
YdL start lo ->w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
history_writer_sites s lower ->history_read_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Spot KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
pose proof(proj2(proj2(proj2 Spot)))as Digit.
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&TsG&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykf op))as[Ar|Ar].
{ destruct(YgLY input ctxt s0 k a b op lo D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLO start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)
as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[left|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgCu a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YJZ input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi.
pose proof(low_spot_up start lo x Spot Lo)as SpotX.
pose proof(YjHN input ctxt s0 k a kb x D Site Key(proj1(proj2(proj2 SpotX))))as KeyX.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs TsG BL ltac:(change(w2n Yz)with scratchStart;lia))as(KeyAway&_).
apply W;[unfold YSv;lia|lia].
Qed.
End History.
End Qcse.

Module Qcsf.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO QfT QvL QdV QmQ Qaq Qa5 QiC Qkp Qdf Qem Qas QbR.
Import SourceSemantics.
Import HostMemory.
Import QcbX QbA Qd7 QdC QTS QbUq QbUv QiF QG QhQ.
Import QcbY QcVh Qi4 QfY Qdg Qov BBCopy Qlx Qjf Qai Qan QaF Qaj QiR.
Import Qe7 QcKz QcL0 QbNn QY QbAY QZ QbY Qzg QrS QHC Qb3 Qau QbP QbM Qav Qcz Qet QbS5 QlD Qxh QcUt.


Import QuY Qcp0 Qcsc Qcse.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).



 
Theorem history_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n YG<=w2n lo ->w2n bo<=floor ->
Ykb head lower L ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_mutation_sites head lower ->
history_writer_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfw))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)YmX))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YLX(Yl a)ev rec l)by(rewrite Eq;exact(Yg1G pre ev rec tail l Fr Inv)).
pose proof(Yi2o pre a ev msg rec l(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YGa start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymq start pre Yca lower M(Yae guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YF0 a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YLX a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2l start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;apply W;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGa start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVb input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qcsf.

Module Qcsg.
 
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
Import QaA QY QT Q1X QU QZ QaC QgO QQ Qab QJ Qac Qb2w Qkk QiX Qoh Qazx QaI QaR QN Qaq Qas QaQ Qad Qbt QaW Qae Qaz Qd0 QuY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n msg+176<=w2n b/\YB b len addr.

 
Definition journal_word {F}(s:state 64 F)(bs tx log msg fence first addr:word 64):=
exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\(w2n addr+8<=w2n bs/\w2n b+len<=w2n log) /\
YB b len addr.

Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YQA s t hp stop log ->
journal_word s bs tx log msg fence first addr ->
journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(Yqu s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YU4 s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YB in Cell;apply W;[left;lia|].
destruct L;lia.
Qed.

Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybl s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ykj s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(Yfg _ _)Apart _ _ Own)Cell).
- apply(YvG s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YB,YU in*;lia.
Qed.

Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:Yam s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YDf root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)
as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_
&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.

Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:Yam s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yect root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End Qcsg.

Module Qcsh.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaA QgG QbJ Qbg QaB Qb6 QbHl QbEg QdZ QT Q1X QtB QbHL QdI FirstDirectRows QIz QrX Qvz QAT Qap Qmy Qh3 QaC QaU QQ Qa8 Qe8 Qaw Qu1 QdW QE9 QiA Qao QJ Qac QcJg QaI QaR QN Qaq QvN Qa2 Qaz Qby QaQ Qad Qay Qamn Qae.
Import Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.
Import Qd0 QuY Qcsg.

Local Example journal_parameters:
sget(QiA.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiA.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiA.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya1 x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
YeXZ u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeXU u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvN.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhH u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIz.YeXW)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIz.YeXX)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeXb e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcF u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach Yz4 e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n(YE bs) /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YB in Cell;destruct Order;lia. }
assert(Past:w2n a+8<=w2n(YE bs))by exact(proj1 Off).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_introl Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(Yqu e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(YfgJ e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QgG.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y8r _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[lia|].
change(w2n h+8*4<dimword 64);rewrite YEN in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YFz x2 x5 bs tx msg fence first h(Yab h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeXj h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End Qcsh.

Module Qcsi.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbEu QT Qzu QAT QZ Qap QlI QQ QjV Qao QJ QcJg Qjh QN Qa2 Qad Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.
Import Qd0 QuY Qcsg.

Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEv ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeD in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeXg x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply YgU in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeXg x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeD in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXe x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YlP in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXi x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YlP in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YmZ _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(Yfb9 h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEv ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End Qcsi.

Module Qcsj.
 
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
Import Parameters.
Import Qeo Qbg QkP Qxf QbMw QbHk QbHn QbHm QT Qkv Qd3 QgA Qfb Qb3 Qet QGW QAT QGa QaJ Qap QFs QbM Qaj QwN QEe QaC QaU QgF Qoo QQ Qa8 QbP QCY Qbm QsJ Qab QJ Qgr Qag QcJg QcVO QS8 QUG QcVP QcVQ QhT QeN QaI QN Qaq Qa2 QG QkM Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Import Qd0 QuY Qcsd Qcsg Qcsh Qcsi.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
scratchStart<=w2n rec ->Yay h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
(w2n kb+32<=w2n bs/\w2n kb+32<=w2n addr) ->
YlN ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros(Kgap&Kaddr)Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YB in Cell;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y0G(Yh guestFn_op_tstore)h P Move YKl _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At Current En Body Flow.
exact(YB6 _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YJf x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YWZ z ev rec _ _ LowWord Stack
(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YJf x z ev rec Fr Gap
(YfiL x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YWZ z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->Yay s ev rec ->
YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
YdL start addr ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Spot Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YjHN input ctxt s0 k s kb addr D Site Key(proj1(proj2(proj2 Spot))))as KeyA.
destruct(Ylp input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcD s ev rec St)as Low.
assert(Cells:YlN ev rec addr/\YeC ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YT9;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YVg _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycl s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yay h ev rec)by exact(Yer s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
End Qcsj.

Module Qcsk.
 
Import QaR.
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qar QU QdC QdV Qb3 QaJ QaX Qbe QaC Qa4 QaL QbP Qcu Qcg QJ Qac QfT QcbZ QYs Qmq Qjf Qiv QcJg QcVR QcJ QiI Qaa QN Qaq Qas QG Qaz Qad Qct Qae QlD Qfn Qxh QcUt.

Import QuY Qcp0 Qcsg Qcsh Qcsj Qcsf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Lemma history_journal_words a b:
Y7 a bs tx msg fence first sel ->
Limit a ->
w2n bs<=w2n log ->
(forall x,w2n lo<=w2n x ->w2n x+8<=w2n bs ->
journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)End Words.
assert(Max:w2n hp<=w2n Yz).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
split;lia.
Qed.

Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->Keep a b).

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->YdL start lo ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_table_sites head lower ->
history_mutation_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound ltac:(lia)).
intros x LoX _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap(low_spot_up start lo x Spot LoX)Mode).
Qed.
End History.
End Qcsk.

Module Qcsl.
 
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
Import HostMemory.
Import QhB Qd1 QU QdC QdV QwA Qh0 QaX QQ QJ QfT QcZl QlD Qia Qpk QN Qaq Qas Qad Qct Qae QuY Qcp0 Qan.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YjHO {F}(start:state 64 F)(a:word 64):YdL start a ->88<=w2n a.
Proof.
intros(Le&_);assert(Low88:88<=w2n(YG:word 64))by(vm_compute;discriminate);lia.
Qed.

Section Finish.
Context {F:Type}(lo bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:
88<=w2n lo ->mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
(forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n lo<=w2n base ->w2n base+len<=w2n bs ->
YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->
Ye3 dir(w2n bo) (w2n tx)sel a ->
exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
Yqw a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n lo<=w2n base/\w2n base+len<=w2n bs) ->
forall p,YB base len p ->memory b p=memory a p).
Proof.
intros LowPl M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yevo a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yo in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YNS _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YieA a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaC.YJ)by(vm_compute;discriminate);lia) (Sizes base len Pick)ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaC.YJ)by(vm_compute;discriminate);lia)p Cell).
Qed.
End Finish.
End Qcsl.

Module Qcsm.
 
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae Qd0 QuY Qcr2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
w2n YG<=w2n bs ->
forall owns,Y7 a bs tx msg fence first owns ->
forall addr,YdL start addr ->w2n addr+8<=scratchStart ->
(exists p len,owns p len/\YB p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcD a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YT9 a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YVg YA a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yy _)E)LiveCell)as I.
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(Ygn3 YA a h t ev cm target r
(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y1v stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGd true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YIF input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJf en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi5K a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(YWZ z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qcsm.

Module Qcsn.
 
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qef Qar QY QU QdC QdV Qb3 Qan QaJ QaX Qbe QbY QaF QoH Qa4 QaL QbP Qai Qcu Qcg QJ Qac Qag QfT QlD Qcba Qcbb Qmq Qjf Qiv QRv Qmh Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qba Qaz Qad Qct Qae Qxh QcUt.

Import QuY Qcp0 Qcsm Qcsk.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b).

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->YdL start lo ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
w2n YG<=w2n bs ->Yi4 head msg owns ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_after_self head lower ->
history_table_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16).
{ intros ev Active;destruct(Yesq a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybi a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybi,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(YvE a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix
(YfT bs tx msg fence first pre a ev Eq Target)Sponge owns R addr SpotA ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qcsn.

Module Qcso.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QkP QbVy QXV QbHP QOu QbHK Qar Qe2 QU Qke Qnk Qau Qan QZ Qap QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai Qcg QJ QeI Qac Q9q Qcbd Qaa QaR QN QkE QG QEo Qxe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcr2.

 
Section Prefix.
Context {F:Type}(low:word 64->Prop)(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=
memory s addr=memory origin addr/\
exists owns,Y7 s bs tx msg fence first owns/\tracked owns low addr.

Lemma watch_forward s t:
YeP s t bs tx msg fence first ->memory t addr=memory s addr ->
read_watch s ->read_watch t.
Proof.
intros Pass Eq(Prev&owns&R&Low&p&len&O&Cell).
destruct(Pass owns R)as(more&T&Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:Yl y=Yl x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(Yuy x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->Yle x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(YUZ x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:
w2n addr+8<=scratchStart ->Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(YgNh stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(Ys5 stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.

Theorem history_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch(YdL start)h bs tx msg fence first addr h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=read_watch(YdL start)h bs tx msg fence first addr in
(ext=true ->forall en z v aa ak,
reached QG.entry_call start(YAW ext)en ->lower<=clock z ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya3 z ev rec/\Rows z) ->
Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand(YdL start)h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame(YdL start)h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand(YdL start)h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame(YdL start)h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand(YdL start)h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand(YdL start)h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame(YdL start)h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand(YdL start)h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack(YdL start)h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack(YdL start)h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K&owns&R&Tr).
destruct(Yij4 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)K). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(watch_frame(YdL start)h bs tx msg fence first addr last l3 Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame(YdL start)h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya3 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward(YdL start)h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(Y6y input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack(YdL start)h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhZ z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(watch_frame(YdL start)h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
Qed.
End Qcso.

Module Qcsp.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgG Qbg QaB QD6 QT Q1X QU Qbf QbHL QdI Qbh QMt Qr2 QQ QcI Qaw QR1 Qab QbD Qag Q5k QiD Q0d QaI QaR QN Qaq Qaz QaQ Qam QaW Qae.
Open Scope N_scope.

Import extra.
Import Qd0 QuY.
Local Opaque evaluate Yi guestAst.

Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
forall owns,Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns/\
forall ptr len a,owns ptr len ->w2n a+8<=w2n bs ->YB ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YR3 s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgJ entry z bs tx msg fence first O
(Yg7 en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf5d u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(Yg7 z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(Yd0 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YR3 mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
left;lia.
Qed.
End Qcsp.

Module Qcsq.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbXj Qc1F Qb6 Qar QT QU QbHN Qan Qaj QO4 QOs QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qcbe Qcbf Q9q Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcsp Qcr2 Qcso.

Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n addr+8<=w2n bs ->
read_watch(YdL start)origin bs tx msg fence first addr ex ->read_watch(YdL start)origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:Yd5 ex bs tx target)by(left;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }

destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQ3(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame(YdL start)origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target(or_introl(or_intror(conj Hi Fit)))Kaddr
(conj RMen(conj(Yi3 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame(YdL start)origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya1 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame(YdL start)origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame(YdL start)origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame(YdL start)origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qcsq.

Module Qcsr.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QZq Q8s QbVf Qo2 Qpm Qe2 QY QT Qng Qh2 QbHW QZ QbM Qx6 QaU QgF Qbq QqH QQ QbP QeF Qi7 QwZ Qab Qao QJ Qbw Qag Qcbe QS8 QN QkE QdB QG Qd8 Qad Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcso.

Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n addr+8<=scratchStart ->read_watch(YdL start)o bs tx msg fence first addr x ->
read_watch(YdL start)o bs tx msg fence first addr t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward(YdL start)o bs tx msg fence first addr x t _(Low addr Lim)W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Yti x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv(x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).

Lemma history_buffer_end(x z:state 64 F)args p ls rt r:
panSem.code x=Yi ->history_copy_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfh3 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiL x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmJ in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YWZ z ev rec addr _ Lim(proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.

Lemma history_copy_end(x z:state 64 F)r:
mapped x ->history_copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YTE h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yen s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytc y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysl copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y1v copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1(YT9 y ev rec addr Fr Gap(proj1(proj1 I))Lim))K R Lf).
Qed.
End Window.
End Qcsr.

Module Qcss.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QZq QbZp QbHK Qpm Qar Qe2 QY QU Qau QcH QbM Qaj Qn5 QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qcbe Qcbd Qbo Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcso.

Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n addr+8<=scratchStart ->read_watch(YdL start)h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch(YdL start)h bs tx msg fence first addr t \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch(YdL start)h bs tx msg fence first addr u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgW9 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(watch_operand(YdL start)h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand(YdL start)h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame(YdL start)h bs tx msg fence first addr l3 t F3
(watch_stack(YdL start)h bs tx msg fence first addr Ye8 u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack(YdL start)h bs tx msg fence first addr Ye8 u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
destruct W4 as(Prev&owns&R&Tr).
destruct(Yij4 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(Post&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qcss.

Module Qcst.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QZq QbHV QbSD QbSI QbSJ Q8s QbY3 Qar QY QT QU Qke Qnk Qh2 QVE Qan QZ QbM Qaj QaU QgF QqH Qkb Q7t QQ QbT Qa8 QbP Qab Qai Qao QJ Qag Qcbe Qcbh Qcbi Qcbg QS8 Qbo Qaa QN QG Qd8 Qaz Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcso Qcsq Qcsr Qcss.

Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd8 h ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n addr+8<=w2n bs ->w2n addr+8<=scratchStart ->read_watch(YdL start)h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(history_copy_charge input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(YWZ t ev rec addr _ Lim(proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgSy input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzL fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame(YdL start)h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(YWZ z ev rec addr _ Lim(proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->
Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y6N h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl
(Y8g h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yji z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last&_&Field).
exact(conj(Yji fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yy _) (eq_trans F Ft))Field)).
Qed.
End Qcst.

Module Qcsu.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QjA Qb6 QbSC Qfb Qet Qan QaJ Qaj QqH QdH QQ QbT QbP Qbm Qfv Qab Qai QJ Qcbe QS8 QUG QeN Qaa QN QGL QG QVE Qcbg Qaz Qa8 QZ Qae.
Import BBCopy QaF Qac QbM Qcbj.
Import Qd0 QuY Qcso Qcsq Qcst.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd8 s) ->Yad s ev ->
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yaj bs tx ->forall addr,w2n addr+8<=w2n bs ->w2n addr+8<=scratchStart ->read_watch(YdL start)s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcD s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(YT9 s ev rec addr Fr Gap St Lim)as(_&Hand&_).
assert(Byte:List.In op YAT)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(YVg YA s s t ev rec op addr Byte(reached_root _ _)Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(Qaa.Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch(YdL start)h bs tx msg fence first addr h).
{ destruct Watch as(_&owns&Rw&Tr).
split;[reflexivity|exists owns;exact(conj(Ya1 s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
*exact(Yfg3 input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfg2 input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfgY input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(YWZ y ev rec addr _ Lim(proj1(proj1 I))_).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr)Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ YCl Yj1 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_balance_shape(proj1 account_tails_checked)YyA Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ QjA.hash_tail Yj1 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodehash_shape(proj2 account_tails_checked)YyA Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail YBo true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_&Ien&_& (RM&Cache&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End Qcsu.

Module Qcsv.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMQ QbEi QRe Qci Qzu Qan QaJ QZ Qh3 Qai Q2b Qaf Qao QJ QaV Qcd QcJi QcJk Qaa QN Qaq Qas Qa2 QG QbHX Qad Qae QcL.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import list.
Import QY QbEg QbHz Ql3 QT Qax QcG Qft QfO Q2b Qao QJ QN Qad Qae.
Import SourceSemantics Parameters.
Import QbT4 QbEi QZ5 QcM QcJi Qa8 Qby Qaz Qa2 Qd5 QcJg QaR QaA QGb Qjg QbSR QbND Qbd QY QT QU QaJ QZ Qaj QQ QsN Q47 Qab Qai QJ Qcd QcJh QcJl Qaa QaI QN Qaq Qas QG Qad Qbt QbgZ Qbga.
Import extra.
Import Qcq.


Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC Qbc QbEf Qvz Qay Qamn QaD.
Import QbEg Qab Qav1 QKZ QdI Qae QzR Qh3 QvN QB8 FirstDirectRows Qap Qb8.
Import Qag QbEh QbBf QdP QhT Qbg Qbq Qaa Qa3 Qg7 QcJh QbEi QbHZ QY QBn Qac Qbj QFg QaA QhH QbgP Qb6 Qaq QcJg QaR QZ Qar Qd0 QcJl QcJm QcJn QcJi Qcbp.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Opaque evaluate.
Local Opaque evaluate Yi guestAst.

Local Example world_unique:List.filter world_mark(subs Yfv)=[Yco].
Proof. vm_compute;reflexivity. Qed.
Definition low_base {F}(start:state 64 F)(base watch:word 64):=
Ybc start watch/\w2n YG<=w2n watch/\88<=w2n base.
Definition watched_cache {F}(start s:state 64 F)base len watch:=
YB base len watch/\24<=len/\
exists ws item hp,Ya9 start ws/\
Yo s hp/\w2n hp<=w2n Yz/\YbU s hp ws item/\
low_base start base watch/\w2n base+len<=w2n hp/\Yav(Y8F base len)item.

Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yco x ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->
QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Yco x YxR(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell&Size&ws&item&hp&Work&H&Hi&Ready&Lo&Top&Apart).
pose proof Work as(Floor&_&_&nib&K&Nk).
pose proof(YhyO input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Yco,x))))by exact(N.le_trans _ _ _ Cut(YaO _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
destruct Lo as(LowNib&Spg&Wide).
pose proof(LowNib nib K)as Gap.
refine(YhyS input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Y8F base len)
D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YG)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[exact Wide|exact(conj Size Top)].
- exact(YhyT input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.

Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yco x ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->
evaluate(Yco,x)=(Some(panSem.Return val),t) ->
memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(Ywr _ x x t _ _ _ _ _ val(lr0 _ _)Run)
as(b&ls&rt&v&z&last&En&Body&_&End& ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.

Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yfv s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
(forall x,lreach Yfv s Yco x ->watched_cache start x base len watch) ->
YhyK s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Yco).
{ assert(In:List.In p(List.filter world_mark(subs Yfv))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YN Y1a]in Call|-*;try contradiction;
destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Here.
destruct Call as(_&Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.

Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->low_base start base watch ->Yav(Y8F base len)item ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->
YhyK c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(Yfad c y ws item bs pl rows n bo arr tx log builder msg fence first
Yco[Var Local(strlit "addr");Var Local(strlit "key")]M Key
(Yfaf c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))
as(last&Heap&_&Limit&_&Ready).
destruct R as(H&_&Lim&_&_&_&Size&First&_).
destruct(YhyY c y hp(proj1 M)H Lim(Yac _ _ _ _ Inside))as(top&Ptr&Grow&Max).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.

Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_storage_original)c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->low_base start base watch ->Yav(Y8F base len)item ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YhyB c bs tx msg fence first watch ->
YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YZB _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y1J mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm(YhQ c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_&_&_&hm&o&f&w&R&_).
assert(OwnM:YhyB mark bs tx msg fence first watch).
{ destruct Own as(X&b&n0&RT&Block&Region&Part).
exists X,b,n0;exact(conj(Ya1 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(YhyG mark marked value Mk
(Yhyb mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr&_&Max&_).
assert(Hc:Yo c hm).
{ unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yho(Yh guestFn_record_pre_state_read)mark marked(w2n hm)value
(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid&Hp&Span).
destruct(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as((hp&H&_&Lim&_&WC) &_&_&top&_&_&_& (H1&_&_&_&_&_&Size&End&_) &_).
unfold Yo in H,H1;rewrite H in H1;injection H1 as<-.
assert(EqTop:hp=mid).
{ unfold Yo in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys
(Yn _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.

Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_storage_original)c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->low_base start base watch ->Yav(Y8F base len)item ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Y7 c bs tx msg fence first X ->X base len ->YB base len watch ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
pose proof RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YS bs pl rows n bo arr tx log builder fence first).
assert(B:Y7 c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(Yid c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.

Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n watch+8<=w2n(YE bs) ->
(forall x,Yam x bs pl rows n bo arr tx log builder msg fence first ->
globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->
YdH s x(w2n(YE bs))52 ->YhyB x bs tx msg fence first watch) ->
YhyK s watch ->
evaluate(Yfv,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr _ s s t _ _ _ _ _ ret(lr0 _ _)Run)
as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDP)as ->.
pose proof(YhH s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHm(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M)Sk Order Rc Body)as Rz.
destruct(Yjp(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
pose proof(YhH z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
destruct(YhyF x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State&Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World
(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_introl Above)).
Qed.

Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->low_base start base watch ->Yav(Y8F base len)item ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
216<=w2n bs ->Y7 c bs tx msg fence first X ->
X base len ->w2n watch+8<=w2n bs ->YB base len watch ->
evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yam c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order
ltac:(destruct Order;lia)_ _ Run).
- intros x Rx G Dm B W.
pose proof(YKs c x(n2w 88)bs pl rows n bo arr tx log builder msg fence first RM
(N.le_refl 88)Floor Order G Dm B(fun p _ _ H=>W p H)X RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yid x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End Qcsv.

Module Qcsw.
 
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
Import list.
Import QaA QgG QbgP Qb6 QbHi QbHo QbHj QbHk QbN1 QBM QhE Qb8 QY QT QBn Qun QdI FirstDirectRows Qvz QB8 Qap QbNG Qh3 QaU Qoo QFG Qkb Qsu QcJt QdH QQ Qa8 QgD Qbc Qe8 Qaw Q1O QwZ Qab QaD QdW Qao QJ Qac QcKL Qbz QiD QaI QmS QaR QN Qaq Qas Qa2 QEo Qaz Qby QFg QaQ Qad Qay Qae.
Import Qzw Qd0 QuY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Definition history_buffer_reservations {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=
forall X,Y7 x bs tx msg fence first X ->
Y7 y bs tx msg fence first X/\
forall b len a,X b len ->sel b len ->low a ->YB b len a ->memory y a=memory x a.

Lemma history_buffer_reservations_frame {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first sel:
Yl y=Yl x ->history_buffer_reservations low x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya1 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.

Lemma history_buffer_reservations_trans {F}(low:word 64->Prop)(x y z:state 64 F)bs tx msg fence first sel:
history_buffer_reservations low x y bs tx msg fence first sel ->
history_buffer_reservations low y z bs tx msg fence first sel ->
history_buffer_reservations low x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma history_buffer_reservations_low {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first sel:
Yb6 x y bs tx msg fence first ->
(forall a,low a ->w2n a+8<=w2n Yz ->memory y a=memory x a) ->
history_buffer_reservations low x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;[exact L|lia].
Qed.
 
Lemma history_warm_storage {F}(low:word 64->Prop)(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
(forall a,low a ->w2n a+8<=w2n bs) ->
216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
Yam c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
history_buffer_reservations low c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Below Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDP in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD3 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yit c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbC _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeYy x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8t x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)
by exact(YhH z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YTG e hp fl ev msg old fresh warm a b _ Wm Gr(Yit z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
assert(Q:YfyI b hp(YE bs)).
{ right;refine(YeeG hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Yb6 c e bs tx msg fence first).
{ refine(YKs c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans low c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;left;pose proof(Below ptr LoP);destruct Order;lia. }
refine(history_buffer_reservations_trans low e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame low u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyJ e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yd0 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
Theorem history_load_writer {F}(low:word 64->Prop)sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>history_buffer_reservations low s t bs tx msg fence first sel in
(forall a,low a ->w2n kb+128<=w2n a/\ w2n a+8<=w2n bs) ->
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YhzH f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass Span M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low low x z _ _ _ _ _ _(YKs x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct(Span p High);destruct W as[Key|Block];[apply Key;right|apply Block;left];lia. }
unfold YhzH in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(YwS guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiI h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans low x c z bs tx msg fence first _(history_buffer_reservations_frame low x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage low c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
(fun a La=>proj2(Span a La))ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yit x c fl ev a' b' eq_refl Car)L
Order(YhH x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(low:word 64->Prop)(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=
forall X,Y7 x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->low addr ->YB b len addr ->
memory z addr=memory x addr.

Theorem history_load_body {F}(low:word 64->Prop)sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>history_buffer_reservations low s t bs tx msg fence first sel in
(forall a,low a ->w2n kb+128<=w2n a/\ w2n a+8<=w2n bs) ->
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->history_load_words low x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->
qbb h ev rec t/\history_load_words low h t bs tx msg fence first sel.
Proof.
intros Pass Span M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=history_load_words low h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(YhzM I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame low h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low low x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(YiS x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVm _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDi _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yti x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YBZ h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yi0y h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YB in Cell;lia. }
left;refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior
(history_load_writer low sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
Span M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qcsw.

Module Qcsx.
 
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
Import Qjg Qar QT Qun Qvz Qap Qh3 QaC QdH QQ Qa8 Qab Qao QJ QcJb QhH Qvu QcWX QN Qa2 Qaz Qby Q6Z QcWT Qcbl Qaq Qas QaI Qd0 QuY Qcsw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem history_warm_site(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall base len watch,X base len ->w2n watch+8<=w2n bs ->YB base len watch ->
memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhy2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YDm x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as Init.
destruct Init as(RT&_&_&_&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(history_warm_storage(fun a=>w2n a+8<=w2n bs)e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
(fun a H=>H)ltac:(lia)Mx Fr Name(All site x Lex) (Yit x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I High Cell).
Qed.
End Qcsx.

Module Qcsy.
 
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
Import QaA QKx Qb6 QYi QT QU Qan Qaj QOd QQ QbT QsN QnT QVn Qab Qai QJ QiD Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qxe Qd0 QuY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,((account_key_phase true s tx key/\YeS s bs key) \/
(Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key)) ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall X,Y7 s bs tx msg fence first X ->
Y7 t bs tx msg fence first X/\frozen X(YdL start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O(YdL start)s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
pose proof(Yizo input ctxt initial k en last lower)as Kept.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5w en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Kept hp v D Where U P ltac:(lia)H ltac:(lia)Read a(proj1 T)(tracked_below en(YdL start)bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O(YdL start)s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(YdL start) (Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcsy.

Module Qcsz.
 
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
Import Qhh QbZX Qb6 Qc7s QY QU QrP QaC QQ Qb9 QcJd QaR Qaq Qas Qawo QaQ Qbt QaW Qae Qd0 QuY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->
evaluate(YeKp,s)=(Some(panSem.Return ret),t) ->
Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yav X q) ->
forall base len watch,X base len ->w2n base+len<=w2n log ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Yhy5 s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhaK en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(Ya1 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ left;exact High. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVk en bs tx msg fence first hp outer target
(Yb9 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya1 s en bs tx msg fence first Entry X RX)
as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybl _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya7 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qcsz.

Module Qct0.
 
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
Import QcM Qhh QhF Qc7q QbTe Qw3 QKx Q1S Qb6 Qbbf QDI QbTD Qar QT QU FirstDirectRows Qan QrP QnZ QaJ Qaj QaC QQ QbT QsN QnT Q47 Qab Qai QJ Qcd QeI Qag QRU QcWg Qia QeN Qnx Qaa QaI QaR QN Qaq Qas QG QaQ Qct Qae.
Import QY QbUU Qcbr Qcbs Qxe Qd0 QuY Qcsy Qcsz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall base len watch,X base len ->(YdL start watch/\ w2n base+len<=w2n log) ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhH s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\YeS account bs target \/
Ye2 account tx 8 20 target/\Ye2 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Yk3 account bs tx msg fence first target
(Yb9 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)
(YdM s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yb9 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Yk3 account bs tx msg fence first target Ca
(YdM s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgaR input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yb9 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)).
exact(Yb9 account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJe input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya1 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[exact(proj1 High)|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X
Me(YCV en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya1 after en _ _ _ _ _ Frame X RaX)
Away base len watch Own(proj2 High)Cell).
Qed.
End Qct0.

Module Qct1.
 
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
Import Qjl QbYV Qhh QbZ2 Qb6 QbZH Qiz Qar QY QT Qan QaJ Qap Qm5 QgL QQ QsN QnT Qai Qao QJ Qcd QeI QcKd QcKS QhH Qvu QcWq Qaa QaI QN Qa2 QG Qae Q6Z QcWT Qcbt QaC Qaq Qas Qd0 QuY Qct0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n kb+128<=w2n log ->
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall base len watch,X base len ->(YdL start watch/\ w2n base+len<=w2n log) ->YB base len watch ->
memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time Bundle.
destruct(YRV h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body&Addr&Key);subst p.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YDm x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdM x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1H x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya1 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Ycb s bs tx msg fence first target)in Query.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgL.Yd5 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfZ s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys
D Sys(Yn _ _ _ _ _ _ Path Visit)U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size(or_introl R)).
Qed.
End Qct1.

Module Qct2.
 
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
Import Q1S QbgZ Qb6 QbEi Qtz QEl Qar QT QU QrP QaJ QaC Qa8 Qai QJ Qcd Q6Z Qfy QcWE QpL QcWD QhH Qvu QN Qaq Qas QG Qaz Qby Qad QcWi Qcbp QcJn QcJl QeN Qjg Qd0 QuY Qcsv Qcsd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yaj bs tx ->Ygw c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfv/\w2n(YE bs)+64<=w2n log/\Yga c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
Yi9 c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t/\
forall base len watch,X base len ->(YdL start watch/\ w2n watch+8<=w2n bs) ->
YB base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiXO body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Yk2 c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:low_base start base watch).
{ destruct High as((Spg&Nib&_) &_);split;[exact Nib|split;[exact Spg|]].
destruct RT as(xh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&XB);exact(proj1(XB base len Own)). }
assert(Sep:Yav(Y8F base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own(proj2 High)Cell Run).
Qed.
End Qct2.

Module Qct3.
 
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
Import QbgP QbMy Qw3 Qbgc QbTk QbTn QbU8 QbTo QbMu QEl Qar QT Qce Qap QaC QaU QAA QQ Qa8 Qao QJ QhH Qvu QN Qa2 Qaz Qby Qae Q6Z QcWT Qd0 QuY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:
let I:=fun x=>Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->(w2n kb+128<=w2n watch/\ w2n watch+8<=w2n bs) ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YN site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgKM h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op(Pre&Same).
split;[exact(YDm x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVk List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre&Motion).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yk2 x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(YuB ev watch Fr Bad);change(w2n watch+8<=w2n Yz)in Below;lia.
- apply Early;right;lia.
- apply Block;left;destruct Order;lia. }
destruct Eff as[S|W].
+refine(YDm x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _)).
*intros a EndA;apply S;intro Bad;pose proof(YuB ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(YgnY x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).

split.
*refine(YKs x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(YfyD x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After G D B Early Rows).
++exact(YEa x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
(proj1 Order)Gap After G D B Block Rows).
Qed.
End Qct3.

Module Qct4.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qid QkP QGb QIF QfJ Qw3 QbgZ Qef Qb6 Qfn QbUU QDI QbEi Qtz Qiz Qar QY QT Qkv QNW Qfb Qet Qan QnZ QaJ Qap QaF QbM Qaj QwN QEe QaC QgF Qsu QdH QQ QbT Qab Qkz Qai Qao QJ QeI Qac Qag QcKg Qfy QcWb QRv QcKc QcKd QcKS Qia QyB QhH QcWV Qvu QcWi QcWj QcWp QcVJ QcWY QcWr QcKu QeN Qaa QaI QaR QN Qa2 QG Qaz Qby Qru QaQ Qct Q6Z QcWs Qcbo Qcbq Qcbu Qcbv Qcbw Qcbx Qm7 Qaq Qd0 QuY Qcsv Qcsd Qcsx Qct1 Qct2 Qct3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem history_store_dispatch_region input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->YcB bs tx msg fence first s ev ->
lower<=clock t ->YwT lower s ev rec ->Yad s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->
w2n YG<=w2n bs ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
forall base len watch,sel base len ->(YdL start watch/\ w2n watch+8<=w2n bs/\ w2n base+len<=w2n log) ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzd input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.

destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yij5 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
destruct High as(Spot&Under&Room).
assert(Below:w2n watch+8<=scratchStart)by lia.
assert(Above:w2n kb+128<=w2n watch/\ w2n watch+8<=w2n bs)by(split;[exact(YjHN input ctxt s0 k s kb watch D Site Key(proj1(proj2(proj2 Spot))))|exact Under]).
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
refine(Yij7 s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below
Fetch Ms Fr Gap(YcD s ev rec St)Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylp input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YCv s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(YiUj s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
Yam y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiXV h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)
as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiXW y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z)_ _ Regions).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcD s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After
(fun site x Lex=>All site x(Yac _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Prior)En RunY EndY.
set(BundleY:=Yi9 y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y) ->
memory y watch=memory x watch ->BundleY/\memory y watch=memory h watch).
{ intros(R&_)Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY/\Yq8 x y/\
(forall ptr width a,sel ptr width ->(YdL start a/\ w2n a+8<=w2n bs) ->YB ptr width a ->
memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own(conj Spot Under)CellW)Prior)). }
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiXA h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own Under CellW).
- pose proof(YvE s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi1x h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhQ s h bs addr E Read)Ch(Yom s h ws bs E Placed)PW Lex Here En)
as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YDm x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(YvE s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2a s bs pl rows n bo arr tx log builder msg fence first Gd/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Yga h tx).
{ apply(proj2(Ygy s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y58 h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcN s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E
(YCV s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YAV h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdM s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya1 h h bs tx msg fence first eq_refl)|].
destruct(YfT bs tx msg fence first s h ev E Target)
as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YlU bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcD s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:YoK s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2c input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi26 h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
refine(Still(YiXa input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre)_).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own(conj Spot Room)CellW). }
destruct(YiXD input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhQ s h bs addr E Read)Ch(Yom s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)
as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read Yfv input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YDm x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|reflexivity].
refine(YDm s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.

Theorem history_store_dispatch input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->YcB bs tx msg fence first s ev ->
lower<=clock t ->YwT lower s ev rec ->Yad s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
w2n YG<=w2n bs ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
forall base len watch,sel base len ->(YdL start watch/\ w2n watch+8<=w2n bs/\ w2n base+len<=w2n log) ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D
Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qct4.

Module Qct5.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbgP QZ5 QGb Qjg Qb6 QbHi QbHj QbT4 QbEi QT Qkv QNW Qb3 FirstDirectRows QaJ Qap Qaj QwN QEe Qh3 Qkb QdH QQ Qab Qai Q2b Qao QJ Qac Qag Qfy Qm7 Qcbl QcJi QcJl Qaa QN Qaq Qa2 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import Qd0 QuY Qcsv Qcsd Qcsw.
Import ListNotations.
Local Opaque evaluate.

Definition history_load_reads(low:word 64->Prop)(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=
let Pass:=fun x y=>history_buffer_reservations low x y bs tx msg fence first sel in
forall g,reached YA s(Yh guestFn_op_sload)g ->Yl g=Yl s ->
forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words low x z bs tx msg fence first sel.

Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Yay sys ev rec ->YH ev ->
Ydb sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
YkB sys bs pl rows n bo arr tx log builder msg fence first ->
Ygj sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->
history_load_reads(fun a=>YdL start a/\ w2n a+8<=w2n bs)sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(h0&old&fresh&warm&Ptr&_&Bound&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YoB sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylp input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YCv sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Yfv(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(YmF input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)
as(_&ws&item&Low&Work&_&_&_&Prefix&_).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:YbF(Yl h)ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(YcK sys(Yl sys)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(Yfag(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHi.YfiJ h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).

pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo&KeyHi).
refine(storage_read_word(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(destruct High;lia)_ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)as RT.
pose proof(YKs(set_locals ls(dec_clock x))u(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx'
(N.le_refl 88)ltac:(change(216<=w2n bs);lia)Order Gu Du Bu(fun p _ _ H=>Wu p H)X RT)as RTu.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yid u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgIj h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfac x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfad(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Yco[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))
as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
{ destruct High as((Spg&Nib&_) &_);split;[exact Nib|split;[exact Spg|]].
destruct RX as(xh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&XB);exact(proj1(XB base len Own)). }
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qct5.

Module Qct6.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qb6 QT Qah Qkv Qvr QcKG Qfb Qet QaJ Qap QbM Qaj Qa9 QwN QEe Qkb Qsu QdH QQ QbT Qab Qai Qc8 Qao QJ Qag Qfy Qm7 Qcbl Qcbm QcKx QS8 QUG Qaa QN Qa2 QG Qaz Qby Qae Qd0 QuY Qcsv Qcsd Qcsw Qct5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->Yad s ev ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
forall sel,Ygj sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->
history_load_words(fun a=>YdL start a/\ w2n a+8<=w2n bs)s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi2j input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads(fun a=>YdL start a/\ w2n a+8<=w2n bs)s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _(proj1 X)Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi0q input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0p input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylp input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_&Bound).
pose proof Cell as(_&End);change(w2n Yz)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(YT9 s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YVg YA s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcD s ev rec St)Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YoB s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgV s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y/\history_load_words(fun a=>YdL start a/\ w2n a+8<=w2n bs)g y bs tx msg fence first sel).
{ refine(history_load_body(fun a=>YdL start a/\ w2n a+8<=w2n bs)sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
_ Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
{ intros q0[(_&_&Early&_)Under];split;[exact(YjHN input ctxt s0 k s kb q0 D Site Key Early)|exact Under]. }
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
apply(YWZ y ev rec addr _ Below(proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns(Ya1 s g _ _ _ _ _ E owns R)ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.

Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->Yad s ev ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
forall sel,Ygj sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n tx) ->
history_load_words(fun a=>YdL start a/\ w2n a+8<=w2n bs)s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End Qct6.

Module Qct7.
 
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
Import HostMemory.
Import Qe7 Qgd QfY QiF Qar QU QdC QdV Qb3 Qet QaJ QaX Qbe QbY QaF QoH Qa4 QaL QbP Qkz Qai Qcu QqG Qcg QJ Qac Qag Qcbk QfT QlD Qcbc Qmq Qjf Qiv QlZ QcJ QiI Qaa QN Qaq Qas QG Qba Qad Qct Qae QwN Qaz.
Import Qov BBCopy QbM.
Import Qcbn Qm7 Qia Qcby Qru Qef Qmh Qj1 QkC QaA QaR QaC QRv QxL Qaj Qfn Qcbz Qd1 QhB Qh0 Qab QQ Qap Qxh Qe4.


Import QuY Qcp0 Qcsu Qct4 Qct6 Qcsl Qcsn.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),YwL L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw -> ~List.In(w2n op)YmX ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YdD L s a(lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->
w2n op<>85 ->Keep a b).

Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Limit a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n lo<=w2n base ->w2n base+len<=w2n bs ->
YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YdL start lo ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=Yi ->Ykb head lower L ->YqB start(lower+1) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall a,YdD L head a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,YdD L head a(lower+1) ->Ygj sel a) ->
history_after_account head lower ->
history_after_self lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdD L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words lo bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames
(YjHO start lo Spot)
(path_mapped _ _ _ _(conj CodeStart(Qaj.YR _ _ _ D)) (Yn _ _ _ _ _ _ Root At))
(proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85/\forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YwT(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(Yii3 start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd8 a).
{ intro Code;exact(proj1(YGa start a pre CodeStart
(Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdD L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfT bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage
(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge
(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)
c len addr Own _ WordIn).
4:{ refine(conj SpotA(conj SpotB _));lia. }
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy4 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdD L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes
owns R c len addr(Incl c len Own)Own(conj SpotA SpotB)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[exact SpotA|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qct7.

Module Qct8.
 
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
Import HostMemory.
Import Qe7 QfY Qdg QdV Qb3 QaJ Qbe Qap QaF QoH QjT Qa4 QaL Qcu QJ Qag Qcc0 QfT Qxh QlD Qmq Qiv Qe4 QcJ QN Qaq Qas QG Qba Qad Qct Qae.

Import QuY Qcp0 Qct7.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->List.In(w2n op)YnS ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->0<Ybi a ev 16) ->
(forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yvt a ev rec) ->
Keep a b.

Lemma history_last_writers start head lower:
reached QG.entry_call start driver head ->YqB start(lower+1) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->YbR start x) ->
history_launch_words head lower ->history_destruct_words head lower ->
history_other_dispatch lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yii3 start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold Yfw in Writer;unfold YmX in NotLog;unfold YnS.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End Qct8.

Module Qct9.
 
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
Import QT QN Qk4 Qbn Qkl Qav QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdH Qb8 QFS QcA Qbz QZ Qac QoU QkG Qaa Qag Qab QQ Qaj QbFI Qcg QdX QaI Qj3.

Import QbFJ Q8m QaO QgI Qos Qvq QaU Qao QgC QIy QaS Qaf Qad Qci.


Import QbFN Qan QiA QIo QbFR QJr.
Local Opaque evaluate.
Import QqO Qah QbFS.

Import QbFW Qbk Qa9 Qnd QaT QbFX QbFb QYD QbX QbFe QbFf Qbu QzL QzV QbFk QbFl QbFm QbFr QbFu QbFs Qrs QbFv QbFy QI6 QbG5 QbG4 QbB4 QbGC QFd QbGE QbGD QbFY QbG8 QbGF.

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
Import QeC Qir QbmJ QbFb QbFr QbB4 QT QbFe Qah Qpn Qci QbFS Qan Qap Qbu QaT QaF QbGD QaO QbGG QI6 QbFX Qbk Qos QaU QbFl QbFk QbGC QbFu QbG5 QbFJ QbFR QbFN QgC QYD Q8m QgI QIy QdG QiA QbFf Qaf Qao Qs5 QJ QbFy QIo QJr Qaa QN QbFY QG QqO Qad QbX Qrs QbxH QbxN.
Open Scope N_scope.
Local Opaque evaluate.
Import QbyF QCG QhQ QbyG QbGG.
Theorem YjHP input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh f)s ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached(Yh f)s(Yh guestFn_frame_start)head ->
YF head child ->YH child ->
w2n YG<=w2n bs ->YLv start bs ->YhA start bs ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfbn head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFX.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Ye7 Yd3 ProofBatch0085.QbFX.YfcM ProofBatch0085.QbFX.YfcN(Yh f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc5 Yd3 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhL2 input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YGJ head(w2n a)).
{ refine(Yfc8 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(YfeY head hp a(YP _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YGJ handler(w2n a))by(unfold YGJ;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YLI p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQk input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfbv entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTk input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfc9 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YDO entry h x pad)by(unfold YDO;rewrite G;exact RG).
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc6 entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeW(QgC.bodyof b2R)handler a).
{ refine(Yfch entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfco name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _ YeQs _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGG.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfd1 Yfd5 kzg_in entry actual als art child a(proj1 kzg_check)Yfd6 M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdP entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdb entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQp input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfdn entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfe5 entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH0 input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yak _ _(YGn _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfeQ entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkG;lia. }
assert(Full:YeW(QgC.bodyof name)handler a).
{ refine(Yfcm entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qct9.

Module QctA.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QTH Ql3 Qah Qax QaJ QZ Qcs QbN QcG Qft QfO Qc8 Qao QJ QaS QaR QN Qkl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:
YjS[]YA=true/\YhI YA=true/\
excludes_site YlQ Yl2 YA=true/\
List.forallb(YaG YgSg writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QcNI QaS.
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
Import QY QT Qd3 QaJ QZ QbF Qap QaF QbGG QQ QbFI Qj3 QJ Qag QcNI Qbz Qaa QaR QN QG Qkl Qae QcNJ Qct9 QuY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjHQ {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):
code d=Yi ->Y7 d bs tx msg fence first owns ->
reached YA d Ybn s ->
YaJ(w2n addr+8)(globals d) ->
YaJ(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached YA d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
refine(Ym9 YA d _ Code NoReset YgSg Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
Definition quiet_words {F}(low:word 64->Prop)(d s t:state 64 F):=forall bs tx msg fence first owns,
Y7 d bs tx msg fence first owns ->
forall addr,low addr ->YaJ(w2n addr+8)(globals d) ->memory t addr=memory s addr.

Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code d=Yi ->reached QG.entry_call(set_clock k s0)YA d ->
quiet_path d s ->reached Ybn s(Yh guestFn_frame_start)entry ->
mapped entry ->Ybh entry ->YF entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->Yiw entry cm ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
Yy t=Yy final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->
FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
quiet_words(YdL(set_clock k s0))d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr(Spg&_&KeyW&DigW)Alloc.
destruct(YjHQ d s bs tx msg fence first owns addr DispatchCode Rt(Yn _ _ _ _ _ _ AtH Inner)Alloc)
as(hp&Heap&Bound&High).
change(w2n Yz)with scratchStart in High.
pose proof(YjHP input ctxt s0 k f h entry child addr hp addr D
(Yn _ _ _ _ _ _ Site AtH)Kind(Yn _ _ _ _ _ _ Inner Start)
Act Fr Spg KeyW DigW(eq_trans Hp Heap)High(N.le_refl _)Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:YeC child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:Yiw entry(Yaa(memory entry)child 112)).
{ change(Yiw entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(Yfbp entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QctA.

Module QctB.
 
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
Import Qbd3 Qc08 Qc09 QQP QbfK QbfN QbfM QY QT Qk4 Qa3 QU QgA Qh7 Qb3 QZ QbF Qap QjU Qbh QaF QU8 QtD QQ QbT QiU Qgp QxW QoQ Qab Qai Qbn QoU Qj3 QJ Qac Qag Qbz QDN Qkg Qaa QN QG Qxm Qkl Qad QQN Qav QPp Qc0A QDk Qc0H Qaj QcA QiT QcZ QaiI QbI Qc0s Qc0m Qd8 Qbss Qgu QbM Qcg Qmi QcNJ QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcNK Qc1X QuY QctA.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybn s ->
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->(Yl7 s \/YzY s) ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(YzY s ->YhQU s t) /\
((forall root,YzY s ->YiAF s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Yl7 s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words(YdL(set_clock k s0))d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjf ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhO8 s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhOB Ybn s site last msg _(proj1 Ms)Cm R Launch)
as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbI hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbI;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGi en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqb en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5c en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)
as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y2U en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:YiQ ready cr ev rec(n2w 1)msg)by(change(YiQ(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhB7 Ybn s ready endcall cr ev rec(n2w 1)msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)
as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YS1 en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)
as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YUN en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeA en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YzY s ->Yyq entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Ygjr s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbG _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTK en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)
as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Ytv opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV2 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)
as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YiAG input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(Yiw entry msg \/Yyq entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yeb entry final child cr/\
Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:Yiw entry msg).
{ exact(YdEp site entry msg(w2n msg)Room(N.le_refl _)(YzT site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeG input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygjv input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4B child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiQ;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D
(Yn _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry
(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdEp site entry msg(w2n msg)Room(N.le_refl _)(YzT site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by
(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YdbJ en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiL opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmJ in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yen final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhPF input ctxt s0 k entry final child cr out D Hit Men
(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(Yiw entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPP input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.

Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybn s ->
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->(Yl7 s \/YzY s) ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,YzY s ->YiAF s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Yl7 s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words(YdL(set_clock k s0))d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
End QctB.

Module QctC.
 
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
Import Qjl QwP QaA QjA QbXj Qc1F Qb6 Qar QT QU QbHN Qan Qaj QO4 QOs QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qcbe Qcbf Qaa QaI QaR QN QG Qaz Qam Qxe Qd0 QuY Qcsp Qcso.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Yd5 s bs tx key ->Ya s(strlit "addr")key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
forall X,Y7 s bs tx msg fence first X ->frozen X(YdL start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O(YdL start)s t).
{ destruct(YfZ s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(YdL start)input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.

Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n addr+8<=w2n bs ->
read_watch(YdL start)origin bs tx msg fence first addr ex ->read_watch(YdL start)origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }

destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQ3(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame(YdL start)origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Key Kaddr
(conj RMen(conj(Yi3 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame(YdL start)origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya1 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame(YdL start)origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame(YdL start)origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame(YdL start)origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QctC.

Module QctD.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QT Qnk Q8U Qb3 QaJ Qap QAX QbM Qaj QcM6 Qrk Qsz QQ Qab Qai QJ Qac Qag Qba0 QcPL Qk5 Qaa QaI QN QG Qam QEw QPu QiE Qav Qcbe QccW Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcso QctC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QRP QaU QVp Q0U QcOw Qf5 QxQ Qxg QbU QjE Qao QpW Qd0 QuY Qcso QctC.
Lemma external_site_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
w2n watch+8<=w2n bs ->
read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup)Above Old.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above(watch_frame(YdL start)o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End QctD.

Module QctE.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRK Qb8 QY QT Qpa QU Q8U QPy QcLn Qb3 QcA QaJ QZ Qap QaF QaU Qsz Qk3 QQ QjE QbRJ Qab Qbn Qao QJ Qac Qb9 Qk5 QaI Qmc QN Qaq Qas QAh Qam QEw QbmE QPu QiE Qav Qc1I QTC Qcbe QaR Qb6 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcso.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Import Qd0 QuY Qcso.
Lemma launch_warm_watch(low:word 64->Prop)(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
mapped x ->YH ev ->
YfR x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YE1(set_locals ls(dec_clock x))ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
read_watch low o bs tx msg fence first q x ->read_watch low o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18 y z ex(proj1 Mx)Run). }
pose proof(YnL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame low o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
pose proof(proj1(YhQ6 X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).

destruct Rt as(h&os&fs&ws&Ptr&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(Ya7 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low&Span&Top).
refine(Ygye y z ev hp a addr v base len Mx Act
(conj(Ycf y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(Yfg _ _)(proj2(proj1 Gr _ I))_ _ Held)q Cell).
Qed.
End QctE.

Module QctF.
 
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
Import Q6e QEs QQ QJ QN Qad Qav Qcbe QD6 QwZ Qbp Qxe.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import Qd0 QuY Qcso.
Local Opaque evaluate Yi guestAst.

 
Lemma price_watch {F}(low:word 64->Prop)(s t o:state 64 F)ret bs tx msg fence first q:
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Y8 z/\read_watch low o bs tx msg fence first q z) ->
read_watch low o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y8 z/\read_watch low o bs tx msg fence first q z).
refine(proj2(Y1A s t ret P M Run _(fun x H=>proj1 H)_ Code)).
- intros x y G D B(A&Eq&owns&R&Tr).
split.
+unfold Y8,YaL in*;rewrite(f_equal snd G:globals y=globals x);exact A.
+split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(YR3 x y bs tx msg fence first owns R G D B)Tr).
- intros x y(hp&stop&Frame&Keys&_)
((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) &Eq&owns&R&Tr).
pose proof(tracked_below x low bs tx msg fence first owns hp q R(table_heap_before _ _ _ _ Frame)Tr)as Fit.
pose proof(Yti x y bs tx msg fence first owns hp stop R Frame)as Post.
destruct Frame as[H T Al[Lo Hi]_ _ _ _ Keep].
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
split.
+exists stop,fp,sp;split.
*unfold YaL;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exact(eq_trans(Keep q Fit)Eq)|exists owns;auto].
Qed.
End QctF.

Module QctG.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcL Qb8 QY QT Qpa QU Qkd QEs Qax Qb3 QaJ QZ Qap QAX QbM Qaj QgL QcLl QcM6 QaU Qrk QcLA Q9h QpW Qsz QQ QbT Qab Qai QbEz Qao QJ Qac Qag Qba0 QcPK QcPI Qk5 Qaa QaI QN QG QAh Qam QEw QPu QiE Qav Qae Qcbe Qcbg QccY Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcso Qcsq QctF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbU QjE Qbr QxQ Qf5 QbcO Q0U QcPJ QcOw Qd0 QuY Qcso Qcsq QctF.
Lemma launch_delegation_watch(o:S)watch mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\Yh5 op=f0/\mark=Yg6) \/
((op=241 \/op=242) /\Yaz op=f0/\mark=YbX)) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->
YN site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n watch+8<=w2n bs ->
read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow Above Old.


assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3V op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3V op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Ylg x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
Ya x(YgJ op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(Ygc7 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgcN op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi3J en z ex(proj1 Mx)Run). }
refine(price_watch(YdL start)en z o rv bs tx msg fence first watch Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in*.
pose proof(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(Yi52 input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnL x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)
as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|].
exact(history_ext_watch input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body o watch Above
(watch_frame(YdL start)o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End QctG.

Module QctH.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QbXo Qo2 QY QT Qkd Qd3 Qh2 QZ Qap QbU QbM Qx6 QaU QgF Qbq QQ QjE Qi7 Qab Qao QJ Qbw Qac Qag QcQx Qk5 QN QG Qd8 Qam Qav QcR1 QKx Qc1B Qc1E Qbb8 QNC QSF QbmC Qa6 Qb3 Qcbe QbXu QTC Qad QU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcso.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_expand_low q(start x t:S)ev rec site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yay x ev rec ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
exact(Low q).
Qed.

Lemma setup_history_watch(start s h pre:S)f0 ev rec r bs tx msg fence first q:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yad s ev ->Y8 s ->
w2n q+8<=scratchStart ->read_watch(YdL start)s bs tx msg fence first q s ->
let Layout:=read_watch(YdL start)s bs tx msg fence first q in
(forall site name args,Ydr YhW name=true ->name<>strlit "extend_memory" ->YN site name args ->
forall x p ls rt out z,reached(YdK(Yh f0))h site x ->
Y8f s ev rec(ev+n2w 112)%w x ->Layout x ->
QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->
Y8f s ev rec(ev+n2w 112)%w z/\Layout z) ->
evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QkP.YeP s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa6.Ydn in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand(YdL start)s bs tx msg fence first q x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSP s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8f s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI Yg6 _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiJt start x z s site' ev rec args p ls rt out a(proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out
(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQ2 O start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(watch_frame(YdL start)s bs tx msg fence first q s h Eq Init))
(conj(Yen s h ev MG Buf)Ah)).
Qed.
End QctH.

Module QctI.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qd0 QuY Qcso QctD QctE QctG QctH.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QKx Qb8 QY QT Qkd Q8U Qb3 QaJ QZ Qap QAX Qf5 QbM Qaj QaC QcM6 Qbq Qrk QpW QQ QbT Qab Qai QJ Qac Qag QcRd QcRe QcRh QcRj Qk5 Qaa QaI QN QG Qaz QEw QPu QiE Qav Qsz Q8u QccU QccV Qcbe QccX QccZ Qd0 QuY Qcso QctD QctE QctG QctH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma quiet_setup_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
w2n watch+8<=scratchStart ->w2n watch+8<=w2n bs ->
read_watch(YdL start)a bs tx msg fence first watch a ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdK(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->read_watch(YdL start)a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yh5 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7j input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_history_watch start a h pre _ ev rec r bs tx msg fence first watch Kind M Root Eq Fr Gap Ex Pb Arena Below Init _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(SlotAbove:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKz input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ SlotAbove)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiYw a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch(YdL start)a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YQq f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch Yg6 input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low(or_introl(conj Lop(conj Lf eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(YrZ a u h x z Yg6 _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite<-Lf in At,Root,Cbk.
refine(Y9m input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End QctI.

Module QctJ.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QY QT Qpa Q8U QPy QaJ QZ Qap QbU QVe Qrk QRo Qsz QQ QjE Qai Qao QJ Qbw Qac Qk5 QaI QN QG QAh QEw QiE QcNu Qav QaS Qae Qag Qfb QccT Qcca Qcbe QcPE Qaz Qb3 Qxe Qad Qf5.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QctB QuY Qcso QctI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QpW QaU QcOF QS8 QaR QcPF QcPG QcP6 Qab QbM Qaj QcNL QcM6 QbT Qbm Qd8 Qaa Qd0 QctB QuY Qcso QctI.

Lemma history_quiet_dispatch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
w2n watch+8<=w2n bs ->
read_watch(YdL start)a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_&owns&R&Tr).
pose proof Tr as(Min&_).
pose proof R as(hp&_&_&_&Ptr&_&Max&_).
pose proof(tracked_below a(YdL start)bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6S input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:YQD ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached YA a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(r,y) ->
Yaf r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
pose proof(Yer a h ev rec MG Ex)as Sh.
pose proof(Yen a h ev MG Pb)as Bh.
assert(Ah:Y8 h)by(unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:Yj y watch 0=Yj h watch 0).
{ refine(YiFI watch 0 start h y _ ev rec r Kind(proj1 M)Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+exact(Yfyt start h pre h _ ev rec rr Kind(proj1 M)Root Mh Fr Gap
(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah))Pre Good).
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(YiEz watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site Hit)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Generic))Generic)
as(_&child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ _(ex_intro _ h(conj Kind(conj At Inner))))
bs tx msg fence first owns R watch Min(ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(YijS op a u ev rec lower watch _ Fa Ma Fr Gap(YcD a ev rec Ex)Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(Yfyz start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap
(WWcb h _ Kind At Root Eq) (Yer a h ev rec MG Ex)(Yen a h ev MG Pb)Ah Run)
as((((Ev&Cur&Empty&_) &_) &_) &_).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End QctJ.

Module QctK.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qbg QjA QbXh QbTe Qiz Qar QT QU Qan QaJ QZ Qaj QaC QgL QQ QbT QbP Qab Qai Qao QJ Qcd QoY QRU Qaa QN Qa2 QG Qae QcX1 Qcbr QhH Qvu QaR Qxe.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcsy.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem history_alive_bundle input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yi9 q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X(YdL start)en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y/\frozen X(YdL start)en y).
{ pose proof(YDm en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Live)as Initial.
destruct Initial as(Rt&item&address&inner& (Place&Cache) &Gaps&Loc0&High&Rows&Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rt)as(Next&Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(YiTb input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place).
- exact(YgJe input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(YDm y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem history_destruction_alive input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yi9 q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X(YdL start)x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (YDm x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End QctK.

Module QctL.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QjA Qhh QbhH QHK Qef Qb6 Qiz Qar QT QU Qan QaJ Qaj QaC QgL QQ Qa8 QsN QnT Qab Qai Qao QJ Qcd Qac QoY QWg Qnx Qaa QN Qa2 QG QcX2 Q9q QcOc QcPN QhH QR1 QaR Qxe.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcr2.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem history_destruction_getter input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yi9 q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X(YdL start)x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
destruct(YiXx input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first(w2n tx)ws item inner
D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound(conj Rs Pl))as((Rnew&Pnew) &_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.

assert(Query:YiDh y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(Yk3 y bs tx msg fence first key
(Yb9 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
pose proof(Yg7 x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+exact(proj1(YiFg X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry)).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End QctL.

Module QctM.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbYc QbXP QbYR QT QEP QCB QU QaC QQ Qa8 Qab QJ QeI QaI QdF Qaz Qby Qee QlF QaW QB9 QbLm QKq QCe QbYY QYh QbYZ.
Import ReceiptHistoryRelocationStep QccD.
Open Scope N_scope.

Import Qd0 QuY QcqW Qcqb.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.
Import Qd0 QuY QcqW Qcqb.

Theorem history_covered_account_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")address ->Yow tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx1 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QctM.

Module QctN.
 
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QbXS QbXP Qhh QbXR QYh QCe Qb6 QKq QVS QY QT QFr QEP QU QMX QaC QQ QgD QQq Qab Qbs QJ QeI Qag Qb9 QiD QiX Q0j QaI QTr Qas Qnw QaQ Qad Qee QlF QaW Qcp.
Import ReceiptHistoryRelocationStep Q2B.
Open Scope N_scope.
Import panProps.
Import Qd0 QuY QcqW QcqX.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem history_created_transfer_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyE en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDf jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&
Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbW z bs tx).
{ apply(Yfua s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx1 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb6 s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVj z bs tx msg fence first ca account_row stop row
(Yb9 s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeZ8 z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YoS z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YFU s z t tx msg _(YFU z last t tx msg _
(YMc last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y4R s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRH s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y4R z last tx msg stop top Stop Pt(proj1 Le)D B
(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRI z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv
(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2p z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
Qed.
End QctN.

Module QctO.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa QbYd Qhh QbhL QbeX QbeW QbYR QKq QT QCB QU QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QN QdF Qaz Qby QaQ Qee QlF QaW QB9 QbLm.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QccE.
Open Scope N_scope.


Import Qd0 QuY QcqW Qcqa QctM QctN.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem history_created_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yb9 en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Yghv en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)
as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(YZV en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_&_&_&_&Cov);exact Cov.
Qed.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).


Import Parameters.
Import Qd0 QuY QcqW Qcqa QctM QctN.

Theorem history_readable_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yow tx sender \/Ycb z bs tx msg fence first sender) ->
(Yow tx recipient \/Ycb z bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(Yow tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgU6 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Yghw z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QctO.

Module QctP.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qhh QXq Qbex Qbey QCe Qb6 Qblj QbmN QT QCB QU QcR QrX Qan Qaj Qu4 Qm5 QaC QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qcd Qaa QN Qaq QdF QG Qaz Qby Qbp Qam QbLm Q1R QccF QccG QcOc Qxe QaR.
Open Scope N_scope.

Import Qd0 QuY QctO Qcqe.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import Qd0 QuY QctO Qcqe.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL start watch ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
R fin/\Yb6 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Yb6 en x bs tx msg fence first/\memory x watch=memory en watch).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfvX en fin P value M(conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgRK x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yxt x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Yc0 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb6 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb6 z y bs tx msg fence first/\
forall a,YB msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YZ6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YYJ input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(YeL en z y _ _ _ _ _ Oz Keep)|]].

assert(Q:YiDh z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(Yk3 z bs tx msg fence first key Cr(proj1(proj2 Tz)))]. }
refine(eq_trans(transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge key Q Addr(conj(proj1 Tz)(proj1(proj2 Tz)))held(Oz held Input)watch _)Word).
split;[exact KeyEnd|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->
Yow tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb9 en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region Logic.I watch(conj Cell LogEnd))Word).
Qed.

Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL start watch ->
w2n watch+8<=w2n tx ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
R fin/\Yb6 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Input Region Cell LogEnd KeyEnd(or_introl WatchEnd)).
Qed.
End QctP.

Module QctQ.
 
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
Import QEh QjA QDX QB2 QOL QOk Qef Qb6 Qiz QgZ QeE Qar QT Qah QU Qau Qan QaJ QaT Qaj Qa9 Qm5 QaC QxE Qca Qbk QQ Qa8 Qab Qai Qc8 Qaf Qs5 QJ Qcd Qac Qao Qag QoY QMb QN8 Qaa QN QdF Qa2 QG Qaz Qby QJk QccH QhH QcM Qaq QaR Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.
Import Qd0 QuY QctP.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem move_placed_word(X:word 64->N->Prop)base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->
Ya9 start ws ->YtM log items item ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->Y7 en bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL start watch ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
Step t/\Y7 t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low Spot EndWatch.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Pro RX Reg Cell Low Spot EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)
as(_&Own&Word).
split;[|exact(conj(Own X RX)Word)].
exact(YiYC input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YKX _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem history_destruction_transfer_region input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Ya9 boot ws ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL boot watch ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low Spot EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(Gap:YtM log inner item).
{ intros b0 size0 c size[(-> & ->)|(q&I&Seg)]Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0(or_intror(or_intror Piece))Seg)as Away.
unfold YU in*;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydj opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address(w2n tx)kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgK x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(YLp bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After x y eq_refl(conj Rs Pl))
(Ya1 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low Spot EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.
End QctQ.

Module QctR.
 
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
Import QjA QDo QbYI QbkM QbXZ QbhQ Qef Qb6 QHg Qiz Qar QY QT Qah Qce Qan QnZ QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai QJ QoY QMb QcX5 Qaa QN Qaq QdF Qas Qa2 QG QcX6 QhH QbWT QbkN QbhY Qac Qao QaR Qad QccA QccI QccJ QccK QccL QccN QccO Qcd Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.
Import Qd0 QuY QctK QctL QctQ.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws(X:word 64->N->Prop)base len(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Ya9 boot ws ->
X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdL boot watch ->
YjH s bs tx msg fence first ev ->
Y7 s bs tx msg fence first X ->
(forall p len,YcI s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YijJ s watch
(fun q=>Yi9 q bs pl rows n bo arr tx log buf msg fence first ws kb X)main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Spot Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:tracked X(YdL boot)watch)by(split;[exact Spot|exists base,len;auto]).
change(Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory s watch).
rewrite<-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(YijM s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Reg Cell Low Spot EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijQ input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijO input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End QctR.

Module QctS.
 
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
Import QjA Qef QHg Qar Qb8 Qkv Qfb Qet QaJ QbY QbM Qaj QaC QjT Qrk QQ QbP Qab Qai QJ Qfy Qm7 Qcc9 QccP QccA QlZ QHC Qia QyB QhH Qvu QeN QaR QN Qaq QdF QG Qad Qd0 QuY QctR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_destruct_head(sel:word 64->N->Prop)base len watch input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YjH s bs tx msg fence first ev ->
Yr5 s msg ->YrT s bs tx msg fence first ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Y7 s bs tx msg fence first sel ->Ygj sel s ->
(forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg/\size=176))) ->
sel base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdL start watch ->
memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal
(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &
_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase Spot.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)
as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnQ s frames p size).
set(Inv:=fun q:S=>Yi9 q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijG s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(EndWatch:(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176))by(unfold YB in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh&_&_&_&_&_&Max&_&TF&FM&MF&FH&_).
change(w2n hh<=scratchStart)in Max;lia. }
refine(YijK s watch Inv Below
(fun x y=>YDm x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)
YA s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcD s ev rec(proj1 X))
Cut(conj Seed eq_refl)_ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work(or_introl Reg)Cell LowBase Spot Log(proj1 Seed)_ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End QctS.

Module QctT.
 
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
Import HostMemory.
Import QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae Qe7 QoH QaJ QQ Qxh Quq Qus Qau Qaj Qccb Qab Qba.

Import QuY Qcp0 QctJ QctS Qct8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YdL start lo ->
w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_paid_creation_words head lower ->
history_launch_words lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold YnS in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a lower M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[exact SpotA|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QctT.

Module QctU.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qc1F QbNb Qef QY Qnk Qan QaF QbM QgL QG8 Q0U Q7X QZs QcPN QcOc Qnx QaI Qxg QKx QPx QxQ Qb8 QT Qpa QU QPy Qb3 QaJ Qap QAX Qf5 QaU Qrk Qsz QQ Qab QcM9 QVp Qai Qao QJ Qac Qag Qaa QN QG Qam QPu QiE Qav Q9W QccW Q9q Qcbe Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcr2 Qcso QctC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.
Import Qd0 QuY Qcr2 Qcso QctC.

Lemma receipt_lookup_packet_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDh x bs tx key \/Yd5 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg(Old&X&Rx&Track).
pose proof(proj1(YiYO(fun _ _=>False)input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame(YdL start)o bs tx msg fence first watch x en eq_refl(conj Old(ex_intro _ X(conj Rx Track))))as(_&Y&Ry&Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key(YCC x en _ _ _ K eq_refl eq_refl eq_refl)Arg Ien Y Ry watch Ty). }
assert(Q:YiDh en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnC x en _ _ _ _ eq_refl Tx)(YnC x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma sender_lookup_packet_watch(o:S)watch input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5X op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma paid_sender_site_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
YN site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(YeA op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->
read_watch(YdL start)o bs tx msg fence first watch v ->read_watch(YdL start)o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YrZ a u e v fin YbX _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6m site=true).
{ unfold Yi6m;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6x _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.

assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)
as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QctU.

Module QctV.
 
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
Import Qjl Qbg Qc1H Qc1O Qc1B QNC QU Qan Qaj QgL Q3s Qxg QKx Qef QPx QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QbU QAX Qf5 QbM QaU Quo Qrk QpW Qsz QQ QbT QjE Qab Q7W Q0U Qai Qaf Qao QJ Qac Qag QcXJ QcXK Q9W Qaa QaI QN QG Qam QPu QiE Qav Qae Qcbr Qcbe Qxe Qd0 QuY Qcsy Qcso.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read(o:S)watch input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
w2n watch+8<=scratchStart ->read_watch(YdL start)o bs tx msg fence first watch en ->read_watch(YdL start)o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(watch_frame(YdL start)o bs tx msg fence first watch en x eq_refl Old)as(Eq&X&Rx&Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rx)as(Next&Keep).
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(watch_frame(YdL start)o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand(YdL start)o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.

Lemma paid_alive_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
w2n watch+8<=scratchStart ->read_watch(YdL start)o bs tx msg fence first watch x ->read_watch(YdL start)o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(YrZ a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run Below
(watch_frame(YdL start)o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End QctV.

Module QctW.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qd0 QuY Qcso QctD QctE QctG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qxg QxQ Qb8 QT Qb3 QaJ Qap QbU QAX Qf5 QbM Qaj QaU Qrk Qsz QQ QjE Qab Q0U QVp Qai Qao QJ Qac Qag Qcbe QccX QccV QccZ Q9C Qaa QaI QN QG Qaz QPu QiE Qav Qd0 QuY Qcso QctD QctE QctG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma paid_setup_read_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
w2n watch+8<=w2n bs ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
forall x p ls rt out z,reached(YeA op)h site x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->
read_watch(YdL start)a bs tx msg fence first watch x ->read_watch(YdL start)a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(YQM input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZW a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch(YdL start)a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YQq f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch YbX input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low(or_intror(conj Lop(conj eq_refl eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(YrZ a u h x z YbX _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
refine(Y2S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End QctW.

Module QctX.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s QCx Qxg QbXp Qc1E Qc1B Qbb8 QKx Qef QNC QSF QxQ Qb8 QT Qkd Qax Qb3 QaJ Qap QbU QAX Qf5 QbM QgF Qbq Qrk QpW QQ QjE Qab Q0U Q7g Qai Qao QJ Qac Qag QcXL QcXM QcXN QcOw QcR1 Qaa QaI QN QG Qd8 QPu QiE Qav Qa6 Qccd Qcce Qccf Qcbe QccU Qaz QPx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Import Qd0 QuY Qcso QctH QctU QctV QctW.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_watch watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
w2n watch+8<=scratchStart ->w2n watch+8<=w2n bs ->
read_watch(YdL start)a bs tx msg fence first watch a ->
forall pre r,evaluate(YeA op,e)=(r,pre) ->YaW r ->
read_watch(YdL start)a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch(YdL start)a bs tx msg fence first watch y).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkP.YeP a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Yj9 a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa6.Ydn in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand(YdL start)a bs tx msg fence first watch x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSQ a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8f a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI YbX _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiJt start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQ2 O start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- assert(Wm:Ydr YhW name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiEH x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(Yj9 z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+destruct Wm as[Wr|[->|[-> ->]]].
*exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
*destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
*exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(watch_frame(YdL start)a bs tx msg fence first watch a e Eq Init))
(conj(Yen a e ev MG Pb)Ah)).
Qed.
End QctX.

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



Import QbVu QPp QeE QY Qu4 Qa9 Qm5 QoA QmS Qkl QaW Qbe7 Qbe8 Qb6 Qai Qbh QbWR QbWT Qa3 QwZ Qy0 Qbp Qe8 QbeC QbeD QRx QgI Qcv Qcs Qau QfQ Qc8 Qvp QbmR QbeB Qe2 Qci QcR Qjt QjU Qaj Qab QdW Qj4 QwJ Q48 Qaf Qao Qbw Qag QX7 Qaa QG QkT QxJ Qbk0 Qbk1 QaC Qbe9 QbeE QFa QI0 QbeA Qblj Qar QT Qah QeZ Qd3 Qf4 Qce QZ QbF Qap QaF QbI QaU QQ QdG QJ Qac QN QdF QbAB QlL Qxi Qgy Qae QCe Qaq Qad Qd0 QuY Qan QbyG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Context(watch:word 64).
Hypothesis WatchLow:w2n YG<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x/\memory x watch=memory pre watch).
Lemma history_paid_growth(x y:S)hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(Ygh2 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h&_&_&_&Ptr&_&_&_&TF&FM&Top&FH&_).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold Yo in Ptr,Eq;rewrite Ptr in Eq;injection Eq as<-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia))K).
Qed.
Lemma history_paid_emit input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma history_paid_dispatch input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
sourceBase<=w2n bs ->YdL start watch ->
forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low(Spg&_&KeyW&DigW)site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(YghB pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
exact(eq_trans(YhL3 input ctxt s0 k p en child watch hp watch r y D Root Visit A Fr Spg KeyW DigW Ptr Lim(N.le_refl _)ltac:(lia)Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data(x y:S):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygh7 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E)Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->scratchStart<=w2n floor ->YgM p child floor ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both s ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yef YGb prologue=true)by(vm_compute;reflexivity).
refine(Yup prologue p Both history_paid_data YGb _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3g f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcF x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(history_paid_emit input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M
(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(history_paid_data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
Lemma history_paid_both_frame(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YOD pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E)W).
Qed.
Lemma history_paid_scratch(x y:S)ev rec:
Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdA8 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeC ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ygh4 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma history_paid_start(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Both z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(history_paid_scratch st u ev rec(history_paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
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
Import SourceSemantics.

Import QEh QeC Qhh QDX QPG Qb6 QKq QgZ QeE Qar QY QT Qah Qau QcR QaJ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qcd QhH Qvu QN8 Qaa QaR QN Qaq QdF QG Qaz Qby QmE QJk.
Open Scope N_scope.
Import QmR Qk6 Qas QccH QB2 Qef Qd0 QuY QctP.
Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qd0 QuY QctP.

Theorem history_switch_word(X:word 64->N->Prop)base len watch builder input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Y7 en bs tx anchor fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL start watch ->w2n watch+8<=w2n anchor+176 ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Y7 t bs tx anchor fence first X/\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd LowW EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At(Preserve X RX)Region Cell LogEnd LowW(or_intror EndWatch)Initial U P Run Time Sponge Sender Recipient
(YgK en m _ _ _ _ _ sender Preserve SR)
(YgK en m _ _ _ _ _ recipient Preserve RR)
Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))
as(_&Own&Word).
exact(conj(Own X(Preserve X RX))Word).
Qed.
End QctZ.

Module Qcta.
 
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
Import QPq QbeE QbeB QbeA QbfN QbfM Qjt QZ Qbh QbI QaV QbfT Qc1U Qc1V QCe QKx QNP QFa QB2 QPp Qc1W QI0 QM1 Qb6 Qar QY QT QaJ Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qcd Qac Qag QRC QhH QoA Qaa QaR QN QdF QG Qkl Qc1X Qcch Qcci QaC Qaq Qae Qd0 QuY QctY QctZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma history_paid_packet(X:word 64->N->Prop)base len watch input ctxt s0 k lower(en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YX4 pre en bs tx msg fence first ->YhQU en t ->
Y7 pre bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->YdL start watch ->w2n watch+8<=w2n msg+176 ->
memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
Ptr&Mode&Args&Keys&Older)Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final/\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygk7 pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Word)Body Flow TimeP _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH input ctxt s0 k p child D Visit A Fr Low WL)).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YZM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(Ygk5 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
Me Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J)
as(H&Te&Je&sender&recipient&From&To&K1&K2).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _(proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit(proj1(proj2 Seed)X Owners)Region Cell LogEnd WL WH Body TimeP A Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)K1)
(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)K2)
site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qcta.

Module Qctb.
 
Import Qbh Qab QbT QaF Qkl Qc1X QM1 QbfC QdF QcNL QcXP Qaa QaV Qag QKx Qao.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Q7r QbfK QxQ Qap QaU QpW QaN Qag QcXO QcOF Qkm Qaq Qae Qxg QbfC Qef Qka Qb8 QY QT Qb3 Qet QaJ QcNL QaF Qf5 QbM Qbq Qrk QQ QbT QbP Qbm Qab QcO0 Qai QJ Qac QcQv QcXH QcXI QcXR QcP7 QcOw Qwn QcQx QcQw QOO QeN Qaa QaI QN QdF QG QiE Qav QcP8 Qccg Qccj Qcbe QaR QaC Qaz Qan Qaj Qd0 QuY Qcso QctX Qcta.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma history_paid_dispatch_word(owns:word 64->N->Prop)b len q input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
Y7 a bs tx msg fence first owns ->owns b len ->YB b len q ->
w2n q+8<=w2n bs ->YdL start q ->w2n q+8<=w2n msg+176 ->
memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo&Hi).
pose proof RM as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
pose proof BL as WL.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached YA a(Yh(Yaz op))e ->
Yl e=Yl a ->QcO0.paid_ready e(Yaz op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YX3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:Yj u q 0=Yj a q 0)by(unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(YiF2 q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(YiEJ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia)_ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold Yj;rewrite(proj1 WORD_ADD_0).
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
unfold YeA in Pre;rewrite Pre in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables&Journal&Key).
pose proof(YXM e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))
Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(YiYW(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold Ybn;rewrite Call;exact TimeEnd.
Qed.
End Qctb.

Module Qctc.
 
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
Import HostMemory.
Import Qgd Quq Qxg QfY Qef Qdg Qar QT QdC Qus QdV Qau Qb3 QaJ QaX Qbe Qap QbY QaF Qf5 QbM Qaj QoH Qa4 QQ QaL QbP Qjo Qkz Qai QaE Qcu Qcg QJ Qac Qag QfT Qxh Qcck Qccc QlD Qmq Qjf Qiv Qe4 Qmh QdD Qj1 QkC QcJ QiI Qaa QN Qaq QjM QdF Qas QG Qat Qba Qaz Qad QnI Qct Qav Qae Qccl.

Import QuY Qcp0 Qctb QctT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->YdL start lo ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words head lower ->
history_paid_creation_words lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a(lower+1)M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(YijT start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(YfT bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)SpotA ltac:(lia)).
Qed.
End History.
End Qctc.

Module Qctd.
 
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
Import QbYd Qhh QXq QbeX Qya Qbex QbYR QbeN Qef QCe Qb6 QeE QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT Qab Qai QJ Qac Qag Qaa QN QdF QG Qaq Qbp Qad.
Import ReceiptHistoryCoveredTransfer QccF ReceiptHistoryRelocationStep QccG QaC Qaz QaR Qxe.
Import Qd0 QuY QcqW QctM QctO Qcqe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yow tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem history_nonce_word(X:word 64->N->Prop)base len watch input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->
YdL boot watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Yb6 s z bs tx msg fence first/\
memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor ca(Ywd bs tx msg fence first g ca Kg ReadIx)Arg
(conj(proj1 L)ReadIx)X(Ya1 s g _ _ _ _ _ E X RX)watch
(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
assert(Both:Tables z/\Yb6 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YZ6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb9 g z _ _ _ _ _ _ Keep Created).
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(YeL s g z _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(Yxt z u _ _ _ _ _ hp top Frame X(Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru)base len Reg Logic.I watch(conj Cell JL)).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h&_&_&_&Ptr&_&_&_&TF&FM&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
lia.
Qed.
End Qctd.

Module Qcte.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQl Qcw QT Qah QaT Qa9 Qj0 Qbk QcB Qdv Qaf QJ Qjb QN QG Qnd Qh8 Qa7 QlK QdE.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd3 p then[]else
match p with
|Seq a b|If _ a b=>preceding_calls a++preceding_calls b
|While _ b|Dec _ _ _ b=>preceding_calls b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
|Call _ f _=>[f]
|_=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
|S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLo f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry Yd3 witness_read_suffix before_name)(functions guestAst)=true/\
Ye7 Yd3 witness_read_suffix before_name QG.entry_call=true/\
Ye7 Yd3 witness_read_suffix before_name(Yh guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key YaH YsP Yem=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qah.entry_ok forallb.

Theorem YjHR input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_ws_storage_root_of)s ->
FLOOKUP(globals s)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc5 Yd3 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Before)as Code.
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After)).
exact(Y20 input ctxt initial k st D Before).
Qed.
End Qcte.

Module Qctf.
 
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaA Qbbp Qbbu Qbbs Qbbv Qbbw Qbmr Qw3 Qb6 Qbc0 Qfn Qbc4 Qbbz QEl Qb9J Qar QT QU QRe Qan QaJ QaF Qaj QaC QgL Quo QQ QbT Qab Qai QJ Qcd Qgr Qac Qni QhH Qqy Qnx Qaa QN Qnw QG Qad QdE QcB.
Open Scope N_scope.
Import QaR QR1 Qxe Qb3M QcLZ Qcte Qd0 QuY.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem deploy_checks_word X watch main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Y7 s bs tx msg fence first X ->tracked X(YdL start)watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(bs0&nib&B&Nib&Bound).
pose proof(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&BG&_).
rewrite(f_equal globals Ea:globals a=globals y),BG in B;injection B as<-.
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid x bs tx msg fence first O X R(Yg7 s x _ _ _ _ _ X Ex RX))as Joined.
destruct(Ygb2 x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&Keep).
assert(T:tracked Both(YdL start)watch).
{ destruct Track as(W&base&len&Reg&Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y(YdL start)bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite(f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep watch watch(conj(N.le_refl _)(proj2 T))), <- (f_equal memory Ea:memory a=memory y).
destruct WL as(Spot&NibW&_).
pose proof(NibW nib(eq_trans(eq_sym(YjHR input ctxt s0 k a D Root))Nib))as Gap.
apply(YDq a b watch q(proj1 Ma));[|exact Read].
exact(YDG input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
Qed.
End Qctf.

Module Qctg.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfD Qef QcLu QcLt QcM3 QaJ Qsz Qa8 QA1 QcNy QZs Q5v Qai QcOH QcOd Qaa QtX Qbg QbcV Qbc6 QJj QRD QbcC QbcB Qbc7 QyK QY QT QcM0 QbEU Qan QZ Qap Qcb QXU Qbq QRo QpW Qyx QQ QeF Qab Qao QJ Qbw QcOF QN QG Qad Qae QcOG QS8 Qccd Qcbe QaR Qaq QaF.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcso QctU.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).


Import Qax QcG QcY Qdx QcU Qeq Qd0 QuY Qcso QctU.
Lemma creation_output_region(h en:S)second msg f args size b(hp:word 64):
mapped h ->Yhyu h msg ->output_callee f size b ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->
Yo en(Yab hp size) ->w2n hp<=w2n Yz ->
w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp/\w2n msg+176<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YjA(Yks(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCd(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yo9 YiCd _ h en _ _(proj1 YiCe)
(proj1 M)(proj2 YiCe second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yz)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.

Lemma history_creation_pair(h:S)ev rec second msg watch:
Yhyu h msg ->w2n YG<=w2n watch ->w2n watch+8<=w2n msg+176 ->
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc h en second _ M Layout Visit)as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(Ygbp x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6A x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi&TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.

Lemma history_creation_setup(owns:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
Y7 e bs tx msg fence first owns ->owns base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=w2n msg+176 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyu e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0&os&fs&ws&_&_&Max&_&_&_&Mf&Fh&_).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:YQD ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(YiCj watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _
(history_creation_pair e ev rec d msg watch Msg(proj1 WL)WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiC0 input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5g start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5f start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first e x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
destruct(Pass owns RX)as(Y&Ry&Incl).
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned)Cell)]]].
Qed.
End Qctg.

Module Qcth.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QYG QHK QbfV Qef Qar QT Qke Q8J QcMW Qnk Qan QaJ QbF Qap Qbr QaF Qaj QaC QgL Qbq Qsz QQ Qa8 QsN QnT Qab QA1 Qai Qao QJ Qcd QcOL Q7G QWg QcPN Qni QhT Qnx Qaa QN Qa2 QG Qam.
Open Scope N_scope.
Import Qccd Qcbe QaR Qaq Qccr Qccs.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcso QctU Qctg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.
Import Qd0 QuY Qcso QctU Qctg.

Lemma creation_sender_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L&Seed)Enter Body Fl.
split;[exact(YiK4 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YrZ a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz Mx Enter Body Fl Floor Index
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Index))))Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.

Lemma creation_watch_prefix(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(before_mark gc_m1 YbB,h)=(r,t) ->YaW r ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r YYI
(proj1 YiCu)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qcth.

Module Qcti.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef Qch Qsk QjP QyK Qke Q8J Qan QaJ Qap Qbr QaC QaU QCd Qbq QaN QQ Qa8 Qab Qai Qao QJ Qcd Qac Qag QcOL Qcct QcOK QhT QN QG QRT.
Open Scope N_scope.
Import QaR Qaq Qccr.

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import Qd0 QuY Qcth.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.
Import Qd0 QuY Qcth.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).

Lemma creation_watch_stage(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Live y) ->
Yj3 YKc(YFe arm)yes=true ->
(forall u,reached YbB en yes u ->forall site f args,arm f=true ->YN site f args ->
Yhx yes u Live site f args) ->
reached YbB en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached YbB en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbB en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaW v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_watch_first_cut(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YgH m/\P m/\evaluate(YgH,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCu))_(reached_root _ _)Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_watch_to_nonce(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbB h YgH m ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site f args,YNh f=true ->YN site f args ->
Yhx(before_mark gc_m2 YgH)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCu as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgH,m)=(v,y) ->YaW v ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v YNh
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r
YO4 M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qcti.

Module Qctj.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ Qbg QUv Qhh Qb6 Qbbf Qar QT QU Qke Q8J QcLh QcMY QcLf QcLg Qnk Qly Qan QaJ Qap Qbr Qaj QaC QgL QaU Quo Qsz QQ QbT Qab Qai QjV Qao QJ Qcd Qac QcRI QcRA Qccu Qccv QoY QRU Qni QhT Qjh Qaa QN QkE Qa2 QG.
Open Scope N_scope.
Import QaR Qaq Qccr.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Import Qd0 QuY Qcsy Qcti.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import Qcbr Qxe QR1 Qd0 QuY Qcsy Qcti.
Theorem created_alive_word input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
Y7 en bs tx msg fence first X ->tracked X(YdL start)watch ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yk3 x bs tx msg fence first target
(Yb9 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Kp Kb))eq_refl(proj1 I)
X(Yg7 en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun g=>fst g watch)Data)Mid).
Qed.

Lemma creation_alive_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKT input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
rewrite<-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch
D Site Rp U P Lz Floor Index Addr Cx(Yg7 w en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbB h YgH m ->
Y9b m ev bs tx msg fence first ca ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site args,YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8L input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(Yija X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qctj.

Module Qctk.
 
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QbbT QbZW QUv Qhh Qbbp Qb6 Qar QT QU Qke QcLq QcLx QcLh QcMY QcLf QcLg Qly Qan QcA QaJ Qap QSs Qbr QaF Qaj QaC QgL QaU Quo Qsz QQ QbT Qa8 Qe8 Qab Qai Qbn QjV Qaf Qao QJ Qcd Qac Qccq Qxe QR1 Q9q QcRJ QcRM Qccw QWg QcPN Qni QhH Qbz QhT Qfd Qnx Qjh Qaa QN QkE Qa2 QG QdE QcB QRe.
Open Scope N_scope.
Import QaR Qaq Qccr Qd0 QuY Qcr2 Qctf Qctj.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_word X watch main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Y7 en bs tx msg fence first X ->tracked X(YdL start)watch ->
memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Yk3 e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
pose proof(Yg7 en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(YiFg(fun _ _=>False)input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie X RE watch Track)as Held.
rewrite(f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Sys(Yn _ _ _ _ _ _ Sub Post)U P Tail ltac:(lia)Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx(Yg7 mid x _ _ _ _ _ X eq_refl(proj1(P1 X RE)))Track).
Qed.

Lemma creation_deploy_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKZ input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite<-Bundle.
refine(deploy_word X watch YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(Yg7 x en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.

Lemma watch_to_nonce_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
YdL start watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End Qctk.

Module Qctl.
 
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
Import HostMemory.
Import extra.
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR Qccm QR1 QcRN Qccx QcOa Qni QcOb QhT Qaa QN QdF Qa2 QG Qaz.
Open Scope N_scope.
Import QaR Qaq Qccr Qd0 QuY Qctd Qctk.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->
YdL start watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKc input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
rewrite<-Bundle.
exact(history_nonce_word X base len watch input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time
(Yg7 x c _ _ _ _ _ X eq_refl(proj1(Pack X RA)))Reg Cell JL BL WL WH).
Qed.

Lemma creation_watch_to_start(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->
YdL start watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists m last,reached YbB en YcR m/\Q m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last/\
(exists child,YHE m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->
Yhx(before_mark Ysg YcR)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5C en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w At;exact(proj2(YiDe input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h At Kind;refine(YiDb msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_watch X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D RA Reg Cell JL BL WL WH Below U P Site R Body Low M Fr Gap)as Nonce.
destruct(watch_to_nonce_sites X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcR m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qctl.

Module Qctm.
 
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
Import HostMemory.
Import extra.
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP Qccy QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE.
Open Scope N_scope.
Import QaR Qaq Qccr Qd0 QuY Qctl.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).

Lemma creation_child_watch watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "child_message")args.
Proof.
intros D start builder Below U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKe input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
exact(eq_trans(Keep watch Below)Bundle).
Qed.

Lemma creation_launch_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->
YdL start watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists h z w last v,reached YbB en YcR h/\Q h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\Q w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(creation_watch_to_start X base len watch input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaW v ->Q pre).
{ intros pre v Prefix Good.
refine(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h pre _ v YSu
YiD4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_watch watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysg YcR site args
D Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path Ysg(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w YcR h/\
reached YbB en(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhO(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDo _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below z t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre w Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiD5 w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End Qctm.

Module Qctn.
 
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
Import Qya Qbep QeE Qar QkY QcLF QcLE QIG QcLN Qan QaJ QbT Qab Qai QJ Qcd QcUx QcV9 Qni QhH Qaa QN QG Qaz Qeb QaA QaB Qhh Qb6 QbeV QVS QY QT QU QQ Qac Qag QiD QzR Qaq QdF Qas QaQ Qad Qbt QaW Qcp Qay Qae.
Import Qccm ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaC QaR.
Import Qd0 QuY QcqW Qcqa Qctd.
Local Opaque evaluate guestAst Yi.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem history_created_mark {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Ycb s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall X:word 64->N->Prop,Y7 s bs tx msg fence first X ->
forall ptr len a,X ptr len ->YB ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypb in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&
Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=panSem.Word(Yx stored))in Stored;
change(Yj s tx 56=panSem.Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yk9 s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)
as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=panSem.Word(Yx row))
by(change(Yj(Yl en)tx 56=panSem.Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(YhG s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgVj en bs tx msg fence first addr created_row hp row
(Yb9 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m en(Yx row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf2p en fin bs tx msg fence first created_row(Yx row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_&W&_).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a(or_intror Part)InA).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_creation_prelude(X:word 64->N->Prop)base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->
w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->
YdL start watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(Ya1 s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YVU input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(Order&Buf&_&_&Cap).
destruct Ta as(Live&Ix&Fields&Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret
Ma Live Ix Fields Links Order Buf Before After Ja Cap Del)X RA)as(RB&Saved).
pose proof(Ya1 b c _ _ _ _ _ B X RB)as RC.
pose proof(Ya1 v e _ _ _ _ _ E X(Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg Logic.I watch(conj W JL)).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End Qctn.
