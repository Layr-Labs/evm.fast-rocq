From Candidate Require Import ProofBatch0070 ProofBatch0069 ProofBatch0054 ProofBatch0011 ProofBatch0002 ProofBatch0067 ProofBatch0068 ProofBatch0057 ProofBatch0044 ProofBatch0051 ProofBatch0040 ProofBatch0047 ProofBatch0003 ProofBatch0056 ProofBatch0006 ProofBatch0093 ProofBatch0079 ProofBatch0039 ProofBatch0049 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0013 ProofBatch0037 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0055 ProofBatch0077 ProofBatch0074 ProofBatch0063 ProofBatch0078 ProofBatch0104 ProofBatch0072 ProofBatch0045 ProofBatch0071 ProofBatch0076 ProofBatch0088 ProofBatch0080 ProofBatch0041 ProofBatch0103 ProofBatch0004 ProofBatch0060 ProofBatch0065 ProofBatch0059 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0019 ProofBatch0010 ProofBatch0058 ProofBatch0061 ProofBatch0086 ProofBatch0083 ProofBatch0064 ProofBatch0026 ProofBatch0009 ProofBatch0073 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0095 ProofBatch0097 ProofBatch0081 ProofBatch0101 ProofBatch0062 ProofBatch0075 ProofBatch0102 ProofBatch0096 ProofBatch0100 ProofBatch0082 ProofBatch0087 ProofBatch0094 ProofBatch0098 ProofBatch0099.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qbox.
Import Base Classical.
Import words.
Import panSem.
Import QmQ Qez Qe9 Qd7 Qdf Qh5 Qar Qad Qac Qkp QWG.

Open Scope N_scope.

Import finite_map.
Import QbR QkX QkI Qtc Qh5 Qe9 QaI QaR QcW QaW Qbb QaQ Qas QbA Qad Qae Qcl Qbs QacS Qbd QY.

Import Qyk QmQ Qau9 QtW Qaq Qes.

 
Theorem Yh3j {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
YEX s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,YdB sources b len ->ceiling<=w2n b) ->
exists hp index,Yo s hp/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
Yau index=28/\YaB s hp index/\Yav(Yum(YdB sources)buf)index.
Proof.
intros(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold YU;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End Qbox.

Module Qboy.
Import Base Classical.
Import words.
Import panSem.
Import QmQ Qez Qe9 Qd7 Qdf Qh5 Qar Qad Qac Qkp QWG.

Open Scope N_scope.

Import finite_map.
Import QbR QkX QkI Qtc Qh5 Qe9 QaI QaR QcW QaW Qbb QaQ Qas QbA Qae Qcl Qbs QacS Qbd QY.

Import Qyk QmQ Qau9 QtW Qaq.

Import Qbox Q2o Qb9 Qcj Qes Qad.

 
Definition Yh3k {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=
forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->
Yav(Yum segs buf)r.

Lemma Yh3l {F}(s t:state 64 F)segs buf:
YLj s t ->Yh3k s segs buf ->Yh3k t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp&Hs&Rs&Ns);exact(K hp r Hs Rs Ns). Qed.

 
Lemma Yh3m {F}(s t:state 64 F)hp top ix:
Yo s hp ->YaB s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
Yo t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->
YLj s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:Yx q=Yx ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(Ya7 t h top q ix(YaQ t h q Rq)(YaQ t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.

 
Lemma Yh3n {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
YEX s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,YdB sources b len ->ceiling<=w2n b) ->
Yh3k s(YdB sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(Yh3j s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp&ix&H&N&_&R&Ap).
assert(h=hp)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yx r=Yx ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya7 s hp hp r ix(YaQ s hp r Rr)(YaQ s hp ix R)A).
subst r;exact Ap.
Qed.
End Qboy.

Module Qboz.
Import Base Classical.
Import words.
Import panSem.
Import QmQ Qez Qe9 Qd7 Qdf Qh5 Qar Qad Qac Qkp QWG.

Open Scope N_scope.

Import finite_map.
Import QbR QkX QkI Qtc Qh5 Qe9 QaI QaR QcW QaW Qbb QaQ Qas QbA Qae Qcl Qbs QacS Qbd QY.

Import Qyk QmQ Qau9 QtW Qaq.

Import Qbox Q2o Qb9 Qcj Qes Qad.

Import Qboy.

 
Lemma Yh3o {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:
Yo t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->
Yav(Yum segs buf)ix ->Yh3k t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yx r=Yx ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya7 t top top r ix(YaQ t top r Rr)(YaQ t top ix R)A).
subst r;exact Ap.
Qed.
End Qboz.

Module Qbp0.
Import Qau9 Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb QG Q1x QZ Qac Qab Qd5 Qn6 QfH Qah QRc.
Local Abbreviation allocation:=(YhF false).
Import Qass Qdf Qje Qty Qh5 Qau9 Qb7C QYV QkI QdV QPU QlS QA2 Qhv Qfi QiC Qaty.

Import Qb7D Qcj QsX Qaz.

Import Qbol Qjz Qem.


Import Qbov Qbow QbTN Qboy Qboz QtW Qkj Qes.
 
Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
let segs:=sources in
let ext:=fun p k=>owns p k \/segs p k in
Tables s ->Yby s msg ->Ye0 s bs arr ->
Y7 s bs tx msg fence first ext ->Yb8 segs b0 s ->
Yh3k s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
Tables t/\Ye0 t bs arr/\Y7 t bs tx msg fence first ext/\
Yb8 segs b0 t/\Yh3k t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(Yh3h initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final&Rows).
pose proof(Yei s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&SX&Name&Width&Order&Ready&_).
pose proof Ex as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
assert(h=hp)by(unfold Yo in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,Yum segs buf p n ->88<=w2n p/\24<=n/\w2n p+n<=w2n hp).
{ intros p len[S|(-> & ->)];[exact(Bounds p len(or_intror S))|unfold sourceBase in Low;lia]. }
destruct(YeDf initial s t hp ix buf rv segs M Base Root H Al ltac:(lia)Max Width Ready
(Kai hp ix H Ready Name)Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Ptr&A&Span&New&Ap&Origin&Words).
pose proof(proj1 Span)as Grow.
assert(Kt:Yb8 segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo&End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(Yh3i initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold Yo in P,H;rewrite H in P;injection P as<-;exists top;auto.
- refine(Yh3o t segs buf top(YdA ix arrays)Ptr New _ Ap).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
Qed.
End Qbp0.

Module QAJ.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QbKN QLb Qxb.
Import alignment.
Import Qb7D QbKO Qau.

Import Qbng Qbok Qbol QsX Qaz.

Import QxP Qb7E QbKQ QXz QbKR Qcj Qb9 Q2o QbKS Qjz QBf Q95 QbKP QfH Qb66 Qb7J QbKT QGO Qb7n QM9 QBh Qb7d Qb7i QO3 QzK Qbz QbKU QlS QbKV Qkj Qcq QbN Qcs Qax Qft QfO QiL Qoh Qf7 Qgg Qau9 Qes.

Import Qbou Qbp0 Qboy QtW Qem.

Definition Ykq {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop) :=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let segs:=sources in
YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
Y7 u bs tx msg fence first(fun b k=>owns b k \/segs b k) /\
Yb8 segs b0 u/\ Yh3k u segs buf.

Lemma Yh3p {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop):
Yl v=Yl u ->
Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
Ykq b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E(S&Ex&K&A).
destruct(Yh3f u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E(conj S(conj Ex K)))as(Sv&Ev&Kv).
exact(conj Sv(conj Ev(conj Kv(Yh3l _ _ _ _(YFQ u v E)A)))).
Qed.

Theorem Yh3q input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby s msg ->
Ye0 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
YMu s dir buf ->Ysh s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
pose proof(Yfqu input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnK s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnK m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
destruct(Yh3U input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YpE s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YIs s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(Yf1J input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yf13 s g dir buf En Span)(YK4 s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).

destruct(Yh3p s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh3g input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh3l _ _ _ _ Origin Ka)))).
destruct(Yh3p m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(Yae _ _ _ D)AR B Low Hi Align Key SlA Sa(YpE m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)
as(Sz&_&Ez&Kz&Iz).
exact(Yh3p z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End QAJ.

Module Qbp1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qol Qpf Qw7 Qboe Qbof Qar QhV QY Qah QbG QZ Qcl QxP QQ Qbs QJ Qaq Qas Qm1 Qkj Qco Qa5.
Open Scope N_scope.
Import alignment.

Import Parameters.

Lemma Yh3r {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
Yb8 X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
Yg3 s ws bs pl msg X item ->Yg3 t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrg s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(YfF s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YB in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.

Definition Yh3s(pl bs a:word 64):=w2n pl+64<=w2n a/\w2n a+8<=w2n bs.

Lemma Yh3t bs pl rows n bo arr tx log buf fence first packet stop lo a:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->
Yh3s pl bs a ->YfM owns lo bs arr buf a.
Proof.
intros owns L A B(Start&End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,Yah,YS,Ydi,Ybq.
left;left;left;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Lemma Yh3u {F}(s t:state 64 F)bs pl msg X tx:
Yh3K s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YmK s t tx(Yh3s pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg3 s ws bs pl msg X item ->Yb8(YdG msg item)s t) ->
Yh3K t t bs pl msg X.
Proof.
intros(L&ws&item&W&Data)Dom Byte G(_&Keep)Fields.
split;[exact L|exists ws,item;split;[now rewrite G|]].
pose proof Data as(_&_&_&_&_&_&_&High).
refine(Ywx t ws bs pl msg(YdG msg item)X item _(fun b len J _=>High b len J)).
refine(Yh3r s t ws bs pl msg _ item L Dom Byte(Fields ws item W Data)
(fun a A E=>Keep a(conj A E)) (Ywx s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.

Lemma payload_at_tail {F}(s t:state 64 F)bs pl msg X tx:
mapped s ->reached YbN s Yb3 t ->
Yh3K s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->
YmK s t tx(Yh3s pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
Yg3 s ws bs pl msg X item ->Yb8(YdG msg item)s t) ->
Yh3K t t bs pl msg X.
Proof.
intros M At Payload D B Obs Fields.
refine(Yh3u s t bs pl msg X tx Payload D B _ Obs Fields).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)YbN s _ _(proj1 M)
ltac:(vm_compute;reflexivity)At)).
Qed.
End Qbp1.

Module Qbp2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbm Qn6 QaR QN Qad.
Open Scope N_scope.
Import Ast.
Import Qfn Qw7 Qpf Qbof QAJ Qkj Qas QbR Qboy Qes QaA QbG Qar.
Local Opaque guestAst Yi.

Definition Yh3v {F}(s:state 64 F)bs pl tx msg fence first X:=
88<=w2n pl/\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl msg X item/\
Y7 s bs tx msg fence first(YdG msg item).

Definition Yh3w {F}(s:state 64 F)(fence:word 64):=
forall h ix,Yo s h ->YaB s h ix ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
forall p k,YZ ix p k ->w2n p+k<=w2n fence.

Lemma Yh3x {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R(Used:Prop):
Ykq s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->
Yh3w s fence ->(forall hp,Yo s hp ->w2n hp<=w2n fence+len0) ->
(Used ->Yh3v s bs pl tx msg fence first X) ->
exists Y:word 64->N->Prop,
Ykq s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(fun b len=>R b len \/Y b len) /\
(forall p k,Y p k ->w2n fence<=w2n p/\w2n p+k<=w2n fence+len0) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl msg X item/\Y=YdG msg item).
Proof.
intros(Slab&RT&Keep&Kai)Ceiling Limit Seed.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,Y7 s bs tx msg fence first Y/\
(forall p k,Y p k ->w2n msg+176<=w2n p) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl msg X item/\Y=YdG msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_&ws&item&W&Data&Live).
exists(YdG msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(Yej s bs tx msg fence first(fun _ _=>False)_ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y&Live&Start&Bind).
pose proof Live as(h&os&fs&ws&H&_&_&_&_&FM&_&_&_&_&_&_&_&_&_&Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(YPH s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k[[S|Z]|B]J.
+exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.

Import Qac QmS Qaxk Qb9 Qcj Qyk Qbp1 QxP.

Lemma Yh3y {F}(s t:state 64 F)bs pl tx msg fence first X:
Yl t=Yl s ->Yh3v s bs pl tx msg fence first X ->
Yh3v t bs pl tx msg fence first X.
Proof.
intros E(L&ws&item&W&Data&RT).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(YOL s t ws bs pl msg X item L E Data)|].
refine(YiS s t bs tx msg fence first _ RT(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.

Lemma Yh3z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:
Yl t=Yl s ->YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yh3w t fence.
Proof.
intros E(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)
h ix P R N.
rewrite(f_equal(@globals 64 F)E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(Ya7 s h hp ix index
(YaQ _ _ _(Qaxk.ready_frame t s h ix(eq_sym E)R))
(YaQ _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.

Import Qboe QQ QJ QhV Qco Qah Qm1.
Lemma Yh40 {F}(s t:state 64 F)bs pl tx msg X ws item:
mapped s ->reached YbN s Yb3 t ->
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
Yg3 s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->
YmK s t tx(Yh3s pl bs) ->
Yb8(YdG msg item)s t ->Yh3K t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte(_&Keep)High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)YbN s _ _(proj1 M)
ltac:(vm_compute;reflexivity)At));exact W.
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Ywx t ws bs pl msg(YdG msg item)X item _(fun b len J _=>InX b len J)).
exact(Yh3r s t ws bs pl msg _ item L Dom Byte High
(fun a A E=>Keep a(conj A E))(Ywx s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End Qbp2.

Module Qbp3.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QbnS QkX QbnW Qf3 QbnY QaxV Qb7A QlS QCS Qbna.

Import Qbnb QGO Qd5 Qas Qaq Qkj QZ.

 
Lemma Yh41 {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):
owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->
Yjr s bs tx msg owns(fun b n=>YU b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready&_)a Cell.
destruct Cell as[C|[C|[C|(r&b&k&I&S&W)]]].
- exists bs,80;split;[unfold YU;lia|exact C].
- exists tx,72;split;[unfold YU;lia|exact C].
- exists msg,176;split;[unfold YU;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_&Ap);specialize(Ap packet len b k Own S);unfold YU in*;lia.
Qed.

 
Theorem Yh42 {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
YOR tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(Yh18 tailfin before bs tx msg fence first owns _ Tables
(Yh41 tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo&Hi);apply Keep;intros i Li E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YU in Ap;lia.
Qed.
End Qbp3.

Module Qbp4.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QbnS QkX QbnW Qf3 QbnY QaxV Qb7A QlS QCS Qbna.

Import Qbnb QGO Qd5 Qas Qaq Qkj QZ.

Import Qbp3 QRc Qad.

 
Theorem Yh43 {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->
FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->
FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
Y7 before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h&os&fs&ws&H&Ah&Hi&_).
destruct(Yzg tailfin bs tx msg fence first h owns Tables H)as(old&fresh&warm&Bl&Tr&Wa&G&Rec).
assert(Hb:Yo before h)by(unfold Yo in*;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(Yh41 tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b&k&Ap&W).
apply Keep;intros i Li E;subst a;destruct W as(Lo&Up);rewrite Yq in Lo,Up by lia;unfold YU in Ap;lia.
Qed.
End Qbp4.

Module Qbp5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qjg QhF Qfn Qpf Qw7 Qboe Qbp2 QbNV Qar QT Qah QbG Q8l QZ QQ Qbp4 QFF Qaf QJ Qfc QaR Qaq Qm1 QbO Qad Qa5.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Definition Yh44 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:=
exists ws item kb,w2n pl+64<=w2n ws/\YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycd s ws bs/\Ykl pl bs msg item/\
forall b len,YdG msg item b len ->YU b len packet 96.

Lemma Yh45 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop dir:word 64):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Y7 s bs tx msg fence first owns ->
88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yh44 s bs pl rows n bo arr tx log buf msg fence first packet ->
Yh3v t bs pl tx msg fence first(YY2 t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World
(ws&item&kb&PW& (Live&_&_&hp&old&fresh&warm&Layout&Away) &Placed&Loc&Gap).
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
destruct Layout as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&G&ND&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,YdG msg item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Ready as(Base&_&Wide&R).
intros b len(J&_);exact(Yha s hp _ _ _ _ R Base Wide b len J). }
assert(RH:Y7 s bs tx msg fence first(YdG msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k(J&_)C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=YPH s bs tx msg fence first owns(fun _ _=>False) (YdG msg item)
(Yej s bs tx msg fence first(fun p k=>owns p k \/False)_ RT ltac:(intros b k[J|[]];exact J))RH).
pose proof(Yh43 s t bs tx msg fence first _ packet(w2n stop-w2n packet)RU
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:Yg3 s ws bs pl msg(YdG msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(Ywx t ws bs pl msg(YdG msg item)_ item _ _).
+refine(Yh3B s t ws bs pl msg _ item L D Byte _ _ Data).
*intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold YB in C;unfold YU in Apart.
rewrite Yq in C by lia;lia.
*intros a _ E;apply Keep;intros i I Eq;subst a;rewrite Yq in E by lia;lia.
+intros b len J _;destruct(Bounds b len J)as(Start&Size&Top).
left;refine(conj Start(conj Size(conj _(conj(Gap b len J)_)))).
*intros q Q;unfold Yo in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as<-;exact Top.
*right;pose proof(proj2 J);lia.
- exact(Yej t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma Yh46 {F}(sys after tailfin before:state 64 F)child:
mapped sys ->reached sys_body sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached sys_body sys Yfc before ->
FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(Yak _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)
ltac:(vm_compute;reflexivity)At)as(Safe&Key).
rewrite(Yap _ _(proj1 decoder_keeps_ws)(Yax,after)
(YP _ _(proj1 M)_ _ At)Safe _ _ Child);cbn[snd];rewrite Key.
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)
ltac:(vm_compute;reflexivity)Tail)).
Qed.
End Qbp5.

Module Qbp6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qjg QhF Qfn Qpf Qw7 Qboe Qbp2 QbNV Qar QT Qah QbG Q8l QZ QQ Qbp4 QFF Qaf QJ Qfc QaR Qaq Qm1 QbO Qad Qa5.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Import Qbp5 QZ6 Qol QdB Qah QmT Qpk Qac QQ Qjg QbR.

Lemma Yh47 {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:
mapped s ->evaluate(Ypc,s)=(None,t) ->Yl last=Yl t ->
Yh44 s bs pl rows n bo arr tx log buf msg fence first packet ->
Yh44 last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E(ws&item&kb&PW&Prefix&Placed&Loc&Gap).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YNS s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YlS \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Ypc=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix).
+exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
+exact(eq_trans(f_equal(@be 64 F)E)B).
+intros a _;now rewrite Mem.
- destruct Placed as(lo&hi&L&Forest).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Older&_) &_).
exists lo,hi;split;[exact L|].
refine(Yrg s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End Qbp6.

Module Qbp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG QT Qaqa QaJ Qdh QaX QaY QaE QaD QJ Qac QbH QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).

Section Resume.
Context {F:Type}.
Definition resumed(p:prog 64)(x t:state 64 F):Prop:=
exists y,evaluate(p,x)=(None,y) /\Yl y=Yl t/\clock y=clock t/\
forall name,name=strlit "done" \/name=strlit "go" ->
FLOOKUP(locals y)name=FLOOKUP(locals x)name.

Lemma Yh48 g p q x z t:
child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.

Lemma Yh49 key sh e p x z t:
key<>strlit "done" ->key<>strlit "go" ->
child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists(YcQ x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;
rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
repeat destruct(decide _);congruence.
Qed.

Lemma resume_dispatch(x t:state 64 F):
code x=Yi ->evaluate(YA,x)=(None,t) ->resumed YA x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(YaN YI YA x)as(k&W).
destruct(YRK x t Run)as(b&B).
destruct(Yhj _ _ _ _ C B Run W)as(z&j&J& [(rv&R& -> &_)|(exn&h&R&Handler&H&_)]).
- reflexivity.
- destruct(YCu _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.

Lemma Yh4A {F}(x z:state 64 F)p:
child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=Ya5 x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_|- _=>injection H as<-;reflexivity end. Qed.

Lemma Yh4B {F}(u x y:state 64 F):
follows_route dispatch_edges YV u YA x ->
code x=Yi ->evaluate(YA,x)=(None,y) ->
resumed YfU(Ya5 u)y.
Proof.
intros R Code Run.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=Ya5 u).
{ exact(Yh4A _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct R as(q&c&Q&C&R);injection Q as<-.
destruct R as(q&d&Q&D&R);injection Q as<-.
destruct R as(q&e&Q&E&R);injection Q as<-.
destruct R as(q&f&Q&F0&R);injection Q as<-.
destruct R as(q&g&Q&G&_& ->);injection Q as<-.
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(Yh49(strlit "err")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)G L0)as L1.
pose proof(Yh48 _ _ _ _ _ y F0 L1)as L2.
pose proof(Yh49(strlit "pc")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)E L2)as L3.
pose proof(Yh48 _ _ _ _ _ y D L3)as L4.
exact(Yh48 _ _ _ _ _ y C L4).
Qed.
End Qbp7.

Module Qbp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcO QaV Qbp7 QT QU Qbf Qaqa QaJ Qdh QaX Qbe QaY QbB Qa4 QaL Qcm QaE QaD Qaf QJ Qac QahE Qaa QN QG Qat QbH4 Q0f.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).

Lemma Yh4C {F}(u x y:state 64 F):
follows_route dispatch_edges YV u YA x ->
code x=Yi ->evaluate(YA,x)=(None,y) ->
exists z,evaluate(YV,u)=(None,z) /\Yl z=Yl y/\
clock z=clock y/\eval z Yar=eval u Yar.
Proof.
intros Path Code Call.
destruct(Yh4B u x y Path Code Call)as(v&Step&Frame&T&Keys).
assert(Done:Ya v(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Keys _(or_introl eq_refl));apply YaS. }
assert(Skip:evaluate(Ybv,v)=(None,v)).
{ cbv[Ybv YV Yh guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with|- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false.
rewrite evaluate_eqn;reflexivity. }
exists(YcQ u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq YfU Ybv),u)=(None,YcQ u v(strlit "done"))).
assert(Both:evaluate(Seq YfU Ybv,Ya5 u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold Ya5,set_var in Both;rewrite Both;match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[Yar eval];unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;
rewrite(Keys _(or_intror eq_refl));cbn[Ya5 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yh4D {F}(head last x:state 64 F)j:
frame_trace(Yc4 head)last j ->QbB.driver_prefix head x ->
exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k&T);inversion T;subst.
- unfold Yao in On.
match goal with H:eval _ Yar=_|- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _|- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.

Theorem Yh4E {F}(start sys head x y last:state 64 F)rv:
code start=Yi ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head YA x ->evaluate(YA,x)=(None,y) ->
exists z,QbB.driver_prefix head z/\Yao Yar z=true/\Yl z=Yl y/\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(YdZP _ _ _ _ system_body start sys x dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(YffY start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YWM sys h head(YP _ _ C _ _ Base)Visit Hd)).
subst h iter.
destruct(Yh4C _ x y R(YP _ _ C _ _(Yn _ _ _ _ _ _ Base(Yn _ _ _ _ _ _ Hd At)))Run)
as(z&Step&Frame&T&Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(YaN YI driver head)as(k&Work).
destruct(YahX _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh4D head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(YeQ pre On)as(w&G&Pos&_).
change(eval(dec_clock pre)Yar=Some(ValWord w))in G.
match goal with H:eval _ Yar=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.

Lemma Yh4F {F}(head z:state 64 F)lower:
lower<=clock(snd(evaluate(driver,head))) ->
QbB.driver_prefix head z ->Yao Yar z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(YeQ z On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _(Yck head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(YaO _ _ _ _ Iter)as End.
destruct(evaluate(YV,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End Qbp8.

Module Qbp9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qb52 QbB Qbe QaX Qa4 Qb4 Qdh QaL Qaf QJ QT QN Qax QQO Qao Qa2 Qdv QbU Qci Qjh Q4A Qac.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with
|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f[])_))_=>
bool_decide(x=strlit "done" /\f=strlit "frame_epilogue")
|_=>false end.
Definition Yh4G:=Eval vm_compute in call_closure 5000[](Qdv.callees YV).
Definition Yh4H:=Ydr Yh4G.
Local Example iteration_scope:
forallb(YaG finish_header Yh4H)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yh4H)(functions guestAst)=true/\
excludes_site(fun _=>false)Yh4H YV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Yh4I {F} p(s t:state 64 F):
forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s Ybv t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.

Theorem Yh4J {F}(head mid:state 64 F):
code head=Yi ->reached driver head Ybv mid ->
exists x,QbB.driver_prefix head x/\Yao Yar x=true/\
evaluate(YfU,Ya5(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(Yev4 head _ mid At)as[(Bad&_)|[(Bad&_)|[Bad|[(Bad&_)|(x&Past&On&Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks&Calls&Safe).
assert(Cx:code(dec_clock x)=Yi).
{ change(code x=Yi);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E)IH). }
pose proof(YMG _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfU Ybv))(dec_clock x)Ybv mid)in L.
apply YlP in L as[(Bad&_)|(v&V&_&L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
apply YeD in L as[(Bad&_)|[Wrong|(u&Step&End)]];[discriminate Bad|exfalso;eapply Yh4I;[|exact Wrong];vm_compute;reflexivity|].
apply YFo in End as[(_& ->)|(w&Guard&Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(Yh4I _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End Qbp9.

Module QbpA.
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
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QbB QO5 Qqj Qfv.

Lemma Yh4K {F}(s x z:state 64 F)j:
frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End QbpA.

Module QbpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp8 QhB QT Qd1 QU Qdh QaX Qbe QbB Q5R Qa4 QaL Qcm QaE QaD Qbp9 QJ Qac QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).

Import QaJ QbpA QmT QaV QcO QwA Qb4 Qjo Qaf.

Lemma Yh4L {F}(s t:state 64 F)k:k<>strlit "go" ->
FLOOKUP(locals(YcQ s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
repeat match goal with|- context[decide ?P]=>destruct(decide P);[congruence|]end;reflexivity.
Qed.

Lemma Yh4M {F}(head last:state 64 F)rv:
code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
exists x mid ep fin,QbB.driver_prefix head x/\Yao Yar x=true/\
clock last<clock x/\Yl mid=Yl x/\
evaluate(Qd1.epilogue_call,mid)=(None,ep) /\
evaluate(Ypc,ep)=(None,fin) /\Yl last=Yl fin.
Proof.
intros C Run;destruct(YaN YI driver head)as(k&Work).
destruct(YahX _ _ _ _ Run Work)as(z&j&Trace&E&_).
assert(Off:eval z Yar=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(Yh4K head(Yc4 head)z j Trace(prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[Yar eval Yc4 set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(YeQ x On)as(w&Guard&Pos&Cl).
pose proof(Yck head _ Past)as Here.
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(Yca,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=Yi)by exact(YP _ _ C _ _(Yck head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[Yar eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(YbMO(dec_clock x)z Cx Step)as[(mid&fin&Sel&Done&Frame&Finish&Eq)|(pc&u&_&Call&Eq)].
+destruct(Yevo mid fin Done Finish)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
*exfalso;apply NotGo;rewrite Eq;unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(YfRw(strlit "go")YfL eq_refl _ _ _ Arm Logic.I),
(YfRw(strlit "go")Qd1.epilogue_call eq_refl _ _ _ Epi Logic.I),
(YfRw(strlit "go")YfU eq_refl _ _ _ Sel Logic.I);
cbn[Ya5 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exfalso;apply NotGo;rewrite Eq;unfold YjJ.
do 3(rewrite Yh4L by discriminate).
rewrite(YfRw(strlit "go")YA eq_refl _ _ _ Call Logic.I);
cbn[Ybm Ya5 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbpB.

Module QbpC.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD QwK Qb2 QaH QY Qec QCS.
Import lemmas.
Import Qbj Qfi QZ.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
Ybe s hp r ->YhY s(Yx r)key ->
memaddrs t=memaddrs s ->(forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->
YhY t(Yx r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(YcA s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yan s(Yx r)off v ->Yan t(Yx r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Keep(Yx r)88 _(or_introl(conj eq_refl eq_refl)));[exact V|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite(Keep(array_order(table_arrays_at r)) ((YcZ(table_arrays_at r)+1)*8)_(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold YB,Yfl;rewrite Eq;split;rewrite<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.


Import panLang.
Import Qco QhV QnM Qb58.
End QbpC.

Module QxF.
Import panProps.
Import QaQ Qaq QY Qad Qfi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 QaH Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QaE3 QaE4 Qbna Qbnb Qbnl QaR QaxV QaW Qfi.
Definition YkE {F}(s t:state 64 F)tx:=
memaddrs t=memaddrs s/\be t=be s/\YOR s t tx.
Lemma YTT {F}(s:state 64 F)tx:YkE s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma YDj {F}(s u v:state 64 F)tx:Yl v=Yl u ->YkE s u tx ->YkE s v tx.
Proof. intros E(D&B&Field&Keep);split;[exact(eq_trans(f_equal(@memaddrs 64 F)E)D)|split;[exact(eq_trans(f_equal(@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>Yj z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma YH6 {F}(s u v:state 64 F)p res tx:YkE s u tx ->evaluate(p,u)=(res,v) ->YOR u v tx ->YkE s v tx.
Proof. intros(D&B&O)Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv&_&Bv&_);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(Yh1A s u v tx O D B Next))). Qed.
Lemma Yh4N {F}(s u v:state 64 F)bs tx msg fence first owns addr:
Y7 s bs tx msg fence first owns ->YkE s u tx ->YkE s v tx ->
Yni u tx addr ->Yni v tx addr.
Proof.
intros(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (Du&Bu&U) (Dv&Bv&V) (tab&Slot&Key).
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Cell&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yx src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=Yx src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(Yx src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(Qbna.indexed_row_key_segment_frame u v hp src addr(Yh19 s u tx hp src U Du Bu Ready Fld)Key(eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End QxF.

Module QbpD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaxs Qaxv QaE2 Qax Qdn Qck QnM QhV Qco QcP QaY QFJ QUc Qbl QJ QN QT Qaf Qaa QG Qac QU Qaxx Qb58 QCS Qad Qfi Qa5 Qas QaH Qaxz Qaw9 QaI Qaks Ql0 Qas4 Qaxt Qaxy Qaxw QaE3 QaE4 Qec Qej QdA Qaq QY.
Open Scope N_scope.

Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:
Ybe s hp item ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "ordinal")index ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;value])),t) ->
exists key,addr=ValWord key/\YhY s(Yx item)key.
Proof.
intros Ready T I Run;destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Ybkh _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeP2 _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value;exists(array_keys(table_arrays_at item)+leaf*n2w(Qas.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qas.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End QbpD.

Module QbpE.
Import QaQ Qaq QY Qad Qfi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 QaH Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QaE3 QaE4 QxF Qbnb Qbnl QaR QaxV QaW Qfi QbpD.
Definition reusable_item_returns_indexed_address {F}:=@QbpD.reusable_item_returns_indexed_address F.

Theorem Yh4O {F}(initial s scan:state 64 F)bs tx msg fence first owns:
code initial=Yi ->reached QG.entry_call initial Yb3 s ->
reached Yb3 s YgL scan ->Y7 s bs tx msg fence first owns ->
YkE s scan tx ->
exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\Yni scan tx addr.
Proof.
intros Code Root At(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (D&B&Snapshot).
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Slot&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yx src))in Slot.
pose proof(Yh19 s scan tx hp src Snapshot D B(proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOv Yb3 initial s scan storage_outer_scan_scope Code Root At)
as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
pose proof(YeOz s y tx(Yx src)C Ts Slot Y)as Tab.
destruct(YeP4 y(strlit "outer")(strlit "i")ls rt(Yx src)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybe(set_locals ls(dec_clock y))hp src).
{ apply(Ydi2 scan _ hp src R);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr& -> &Indexed).
exists addr;split;[exact Address|exists(Yx src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(YhY(Yl scan)(Yx src)addr);rewrite Frame;exact Indexed.
Qed.
End QbpE.

Module QvW.
Import Qaq Qmn Qcp QY Qad Qfi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 QaH Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QbpE QxF Qbnb Qw2 QiH QeP QtN QzD Qbnl QaR.
Definition Yix {F}(s:state 64 F)tx hp outer sources:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32(Yx outer) /\
YaP s hp outer/\Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 sources).

Lemma Yh4P {F}(s:state 64 F)tx hp log kbuf outer sources:
YmG s tx hp log kbuf outer sources ->Yix s tx hp outer sources.
Proof.
intros(Ts&Slot&_&_&_&_&_&_& (R&_) &T).
exact(conj Ts(conj Slot(conj R T))).
Qed.

Lemma YLQ {F}(s t:state 64 F)tx hp outer sources:
Yix s tx hp outer sources ->YkE s t tx ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yix t tx hp outer sources.
Proof.
intros(_&Slot&R&Terminal)(Dom&Byte&Outer)Ts.
pose proof(proj2 Outer hp outer(proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D&Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(Yep s t hp outer R Dom Byte Words)(YWo s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem Yh4Q {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:
code initial=Yi ->reached QG.entry_call initial Yb3 s ->
reached Yb3 s YgL scan ->Y7 s bs tx msg fence first owns ->
Yix s tx hp outer sources ->YkE s scan tx ->
Ya scan(strlit "inner")inner ->
exists row,List.In row sources/\Yx row=inner/\Yau row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh4O initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(Yep s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(YWo s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeJI scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOv Yb3 initial s scan storage_outer_scan_scope Code Root At)
as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeOz s y tx(Yx outer)C Ts Slot Y)as Tab.
destruct(YeP4 y(strlit "outer")(strlit "i")ls rt(Yx outer)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybe(set_locals ls(dec_clock y))hp outer).
{ apply(Ydi2 scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(Yeve _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yan scan(Yx outer)24 count/\w2n i<w2n count/\memory scan(Yfl(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(YbO(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeP5(Yl scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End QvW.

Module QbpF.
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
Import Base.
Import panSem.
Import Qxw QAZ Qbj Qbs Q8l Qb77 Qd5 QaO Qar QaA Qcj Qb9 Qae QsF Qb8n Qb4v QCF QlS Qkj Qaq Qmn Qcp QY Qad Qfi Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QbpE QxF Qbnb Qw2 QiH QeP QtN QzD Qbnl QaR.
Import panProps.
Import QaQ Qaq QaE3 QaE4 Qbna Qbnb Qbnl QaR QaxV QaW Qfi.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import lemmas.
Import alignment.
Import Qas0 Qaq Qad Qas QaO QbO Qco QG Qaa Qab Qae QauT QatD QauR Q0Y QatC QauG Qdf Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT Qayo QaR QCE QaW Qbb QaQ Qbt Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QbnS QkX QbnW Qf3 QbnY QaxV Qb7A QlS QCS Qbna Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U Qc4 QbS QD1.
Import QmT Qa5y QbX Qa3 Qaf ProtectedGlobal Qta QJ.
Import Qb5K QtW QvW QxF Qbnb Qkj Qpk Qb4v.

Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

 



 


End DriverReturnLive.
End QbpF.

Module QbpG.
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
Import Base.
Import panSem.
Import Qxw QAZ Qbj Qbs Q8l Qb77 Qd5 QaO Qar QaA Qcj Qb9 Qae QsF Qb8n Qb4v QCF QlS Qkj Qaq Qmn Qcp QY Qad Qfi Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QbpE QxF Qbnb Qw2 QiH QeP QtN QzD Qbnl QaR.
Import panProps.
Import QaQ Qaq QaE3 QaE4 Qbna Qbnb Qbnl QaR QaxV QaW Qfi.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import lemmas.
Import alignment.
Import Qas0 Qaq Qad Qas QaO QbO Qco QG Qaa Qab Qae QauT QatD QauR Q0Y QatC QauG Qdf Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT Qayo QaR QCE QaW Qbb QaQ Qbt Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QbnS QkX QbnW Qf3 QbnY QaxV Qb7A QlS QCS Qbna Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U Qc4 QbS QD1.
Import QmT Qa5y Qa3 Qaf ProtectedGlobal Qta QJ.
Import Qb5K QtW QvW QxF Qbnb Qkj Qpk Qb4v QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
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

Import QAE Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QrX QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG QfV QiX QFk QGV QD0 QeE Qa9 Qah QMw QaB QC6 QMK QzW QHk Qyw Qnw QMX.

Import QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QtN Qd2 QcC Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy Qjh Qzu QNw QkU Qayc QQy QO2 QOi QIE QiH QGp Qawd QHU Qth Qbp Qxw Qb4C QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qej QawR QawH Qfi Qdj QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN QbpF Qxs Qb4C Qb4v.

 
Theorem Yh4R {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:
Yeut s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->
exists hp outer sources,YmG s tx hp log kbuf outer sources/\
(forall ptr,Yf1 sources ptr<->Yf1 prior ptr) /\
(forall row,List.In row sources ->Yau row=32 ->List.In row L) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(Yx row)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
forall h old fresh warm,Ygl s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->
forall row,List.In row sources ->Yau row=32 ->Ybe s h row/\
Yav(YF5(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row/\
forall b len,YZ row b len ->w2n bs+80<=w2n b.
Proof.
intros(_&_& (hp&outer&sources&Reg&_&_&Dir&_&_&Hist) &_&Lay0&_&Ext&Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&_&Pw) &_);exact Pw|]]]]].
- intros row I Width;destruct(Cv _(proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q&J&Addr).
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
destruct(YCA s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq&_).
assert(q=row)by exact(Ya7 s heap hp q row Rq(proj1(proj1(Rows row I)))Addr);now subst q.
-
intros h old fresh warm Lay row I Width.
destruct Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
assert(Registered:Yf1 prior(Yx row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q&J&Addr).
destruct(YCA s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq&Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(Ya7 s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(Yf4O s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext(in_or_app _ _ _(or_introl J))Seg).
Qed.

Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).

 


End FlooredReturnLive.
End QbpG.

Module QbpH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY Qd5 Qpk QsF Qac Qkj QbpG QrP Qxs QvW QtW QxF Qb4v Qb4C QtN Qar QmT Qad QJ Qah QQ QaA QaI Qaq Qas QbpF QCF.
Open Scope N_scope.

 
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).


Variable Good:table_instance ->Prop.
Definition Yh4S(live:state 64 F)(lo:N):=
exists L,Ybw live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\
forall r,List.In r L ->Good r.

Theorem Yh4T(t live:state 64 F)(lo:N):Yh4S live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
exists hp0 outer sources hp old fresh warm,
Yo live hp0/\Yix t tx hp0 outer sources/\Yic t hp0 sources(YdB sources) /\
(forall row,List.In row sources ->Yau row=32 ->Good row) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(Yx row)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
forall row,List.In row sources ->Yau row=32 ->
lo<=w2n(Yx row) /\
Yav(YF5(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row/\
forall b len,YZ row b len ->w2n bs+80<=w2n b.
Proof.
intros(L& (prior& (rn&Nk&Cap&D&Tg& (hp&old&fresh&warm&Lay0) &O&E&Cv) &Fl) &All)Mem Dom Byte Ts.
assert(W:Yeut live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(Yh4R live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0&outer&sources&Dir&Reg&Included&Floor&Pair&Sep).
destruct W2 as(_&_&_&_&Lay&_).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,Yb8 X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:YkE live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold Yj;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_&_&_&_&HpL&_);exact HpL|].
split;[exact(YLQ live t tx hp0 outer sources(Yh4P _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(YgJC live t hp0 sources _
(YgJA live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_&A&Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma Yh4U(t:state 64 F) (lo:BinNums.N):
(Yh4S t lo \/exists ep fin,mapped ep/\Yh4S ep lo/\evaluate(Ypc,ep)=(None,fin) /\Yl t=Yl fin) ->
exists live:state 64 F,Yh4S live lo/\memory t=memory live/\memaddrs t=memaddrs live/\be t=be live/\
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep&fin&Me&Pe&RunR&E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom&_&Byte&_).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)Ypc=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yap(strlit "heap_ptr")(fun _=>false)_(Ypc,ep)(proj1 Me)KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal(@memory 64 F)E)(YNS _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal(@memaddrs 64 F)E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal(@be 64 F)E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal(@globals 64 F)E))Hk).
Qed.
End FlooredReturnLive.
End QbpH.

Module QbpI.
Import Qcg Qag QbY QbQB QbQC QbQA QbQH Q0K Qb8f Qb4H Qb8E QWI Qb6.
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
Import QN QQ QvS Qar QT Qcx Qoy QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QbQp Qdg QY Qqp QpV QaC QbQu Qac QJ QHh QcR QhB QaX Qd1 QwA Qcu QU Qh0 QbR4 Qx2 QbVi Qbae Qbaf Qbap Qok QbR9 Qo3 Qb5P QHg Qb8 QcZ QwY QaO Qpd QaA QbVk Qbp6 QbpB Qbp5 Qw7 QfJ QcM Qaq QbB QaL QcO Qab Qa4 Qaa Qbe Qcm Qat.

Import QbpH Qas QZ6 Qah Qpk QdB QmT Qjg QbR.
Definition cache_safe_row {F}(last:state 64 F)row:=
forall ws item,YaC last ws item ->Yav(YZ row)item.
Lemma Yh4V {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:
mapped s ->evaluate(Ypc,s)=(None,t) ->Yl last=Yl t ->
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YaC last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal(@memory 64 F)E)(YNS s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YlS \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Ypc=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(proj1(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix)).
- exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
- exact(eq_trans(f_equal(@be 64 F)E)B).
- intros a _;now rewrite Mem.
Qed.

Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout:= (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).

Theorem Yh4W endrun tailfin ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->
Yl tailfin=Yl endrun ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
G x/\Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\exists kb,Layout x kb) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
forall ws item,YaC x ws item ->forall b len,YdG msg item b len ->YU b len packet 96) ->
Yh44 tailfin bs pl rows n bo arr tx log buf msg fence first packet/\
exists ep fin,mapped ep/\
Yh4S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first
(cache_safe_row tailfin)ep(w2n packet+96) /\
evaluate(Ypc,ep)=(None,fin) /\Yl tailfin=Yl fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(Yh4M head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&kb&Cx).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YxP;[exact Frame|exact Live]. }
pose proof(Yjb start x mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Cx)as Cm.
destruct(Y80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
destruct(YgXY start mid ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Addr Epi High Pass Pres Cm)as(Ce&ws&item&Old&New&Loc).
pose proof(YQ _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w&q&L&_&_&_&_&Prefix&Gap&Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(Yh4V ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first
Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(Yh47 ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet
(YQ _ _ _ _ Epi M)Root(eq_trans Exit End)).
destruct Ce as(w&q&_&_&PW&Placed&Location&Prefix&_).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia)ws item).
change(YaC(Yl x)ws item);rewrite<-Frame;exact Old.
Qed.


End Exit.
End QbpI.

Module QbpJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaur QmW Qaan Qaus Qaq QcW QaA Qtc Qar QFF ProtectedGlobal Qah Qa3 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qauu Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U.

 

Theorem Yh4X {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YkP,s)=(Some(panSem.Return rv),t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbG k _(Ybx k 5)YkP(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YeFk s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd5I s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YU;right;lia.
+unfold YU;right;lia.
+unfold YU;right;lia.
+intros a _;exact(Keep a).
- refine(YewE s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+exact(YbG(QbR.Yag true)_(Ybx _ 5)YkP ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
Qed.
End QbpJ.

Module QbpK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qez Qaut QEY QcW QacS QbR Qb1 Qar Qs7 Qtc QaH QBS QaA Qbp Qks Qe3 Qmb Qf8 Qjs Qfc QaL QBA QDQ QvT Qbn Qts Qg7 Qa3 Qdk QbZ QaF Qag QQb Qbi Qad QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qav5 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ.

 

Theorem Yh4Y {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YBD false s s t(ValWord child) \/
exists raised dispatch ended val finish,
(reached Yax s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydt raised val,ended) /\Yl finish=Yl ended/\
YBD raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg/\
YfV dispatch msg bs/\Ydc dispatch child msg/\
YaZ dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaU dispatch bs tx msg fence first owns/\
YnG dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan dispatch msg 152 first) /\
YF finish child/\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached Yax s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\Yl dispatch=Yl depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd9S s t(ValWord child)(proj1 M)Run)
as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(Yn _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
destruct(YPf raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)
as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yo depth hp)by(unfold Yo;now rewrite Globals).
pose proof(YbD _ _ _ _ Depth)as Domain.
pose proof(QQb.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(Yew9 s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yag false))Globals)
(f_equal(fun g=>FLOOKUP g(Yag true))Globals))as Kept.
destruct(@YewB F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(Yn8 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:YfV dispatch msg bs).
{ change(YfV(Yl dispatch)msg bs);rewrite Frame;change(YfV depth msg bs).
unfold YfV,Yj in*;now rewrite Mem. }
assert(WarmHandle:Ydc dispatch child msg).
{ change(Ydc(Yl dispatch)child msg);rewrite Frame;change(Ydc depth child msg).
unfold Ydc,Yj in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yan s msg 152 first ->Yan dispatch msg 152 first).
{ intros Slot;change(Yan(Yl dispatch)msg 152 first);rewrite Frame.
change(Yan depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yj in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbG _ _(@YmP F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd9U depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(Yn _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End QbpK.

Module QbpL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Q90 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
End QbpL.

Module QbpM.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs Qnl QarZ QkX QbA QbR.
Import alignment.
Import Qic Qmt Qdf Qd7 Qem Qaz Qan.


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

Import Q6V Qb4i Qb4g Qb4P Qb4j Qb4J.


 
Theorem Yh4Z input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2l YkN b YoU first sys) /\
YFj first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\
YHd first bs pl rows n bo arr/\
YeuU first bs arr/\builder_indices_apart first/\
exists hp directory parts buf,
YeuW first hp parts(fun _=>False)(fun _ _ _ _=>False) /\
YcM first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Yv1 directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp/\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y2r first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\
Ycw parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\
forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->
Ycw parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(YczA input ctxt s0 k sys lower D Sys Cut U P)
as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ymz input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(YczJ b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye6c first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YeuY first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(YeuV first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
split;[exact(proj2(YeuV first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
exists front,directory,(Q4z.Y41 directory last front),buf;exact Catalog.
Qed.
End QbpM.

Module QbpN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QEZ Qtc QCQ Qb1 Qas Qar QiM Qaz QgG Qbt Qcl Qbs QaW Qbb QaQ Qbd Qad Qb2 Qaq Qeb Qno QaH Qac QY QU QN QT QJ Qaf QQ QG.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QavB Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T.

 

Theorem Yh4a {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YeuC s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Yd0M en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YeuD en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yx item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(YaZ(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YeuC fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QbpN.

Module QbpO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qgy QQJ Qeh Qaut QcW Qtc QaA Qb1 Qar QbR QacS Qbp Qad Qap QbF QQ QN QT Qaf QJ ProtectedGlobal Qah Qa3 Qf4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QFF Qb4V Qb5R Qb5T Qb5U Qb5V.
Definition Yh4b:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)Yh4b=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh4c {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjL s child ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFn s t child rec ret hp Yh4b handler_catalog_keys_pair
ltac:(intros k I;cbn[YdA8 Yh4b List.In List.map]in*;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YewF s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QbpO.

Module QbpP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavp Qb7 QaN QaB Qaut QcW QbR Qtc QaA Qb1 Qar QacS Qbp Qad Qfc QaL Qaj Qab QN QT Qaf QJ QQ QG Qac Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Qavq Qb4V Qb5R Qb5T Qb5U Qb5V.
Theorem Yh4d input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ykz "frame_start")Ycg u prepared s ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s/\
YaU u bs tx msg fence first owns/\
YnG u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeHa input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YewF s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(Yag false))Gl)
(f_equal(fun g=>FLOOKUP g(Yag true))Gl)).
Qed.
End QbpP.

Module QbpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavQ QavR Qaus Qtc Qs7 QaA Qb1 Qar QbR Qai QaF QadK Qdk QBD Qae Qad Qap QZ QcW Qa3 ProtectedGlobal Qah QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QavS Qb4V Qb5R Qb5T Qb5U Qb5V.
Definition Yh4e:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)YxC)Yh4e=true.
Proof. vm_compute;reflexivity. Qed.
End QbpQ.

Module QbpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qac5 QVW Qs7 Qb1 Qtc Qez Qar Qap QZ QaZ Qad Qae QQ QG QN QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QavF Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Theorem Yh4f {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yd8F fee,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YeuP s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbpR.

Module QbpS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaus Qtc QbR QacC QacE QacU Qac4 Qf8 QbZ Qap QZ QVW QZX Qah ProtectedGlobal Qa3 QY QcW QaA Qar Qbi Qad Qae Qac Qai QaB QaO Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QavL Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpN Qb5S QbpO QbpP QbpQ QbpR Qb5V.

 

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)Yn2)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)Yfz)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdS child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached YaI en p s ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbG k _(Ybx k depth)p(Check k In)s t _(YP _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YewG s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem Yh4g(s t:state 64 F):
reached YaI en Yn2 s ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yn2,s)=(None,t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd8m en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yh4h(start s t:state 64 F)lower rv:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->
reached YaI en Yfz s ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd8p start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YRH start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QbpS.

Module QbpT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau3 QnS QavB QqK QauB Qe9 Qez QmQ Qtc QdV Qdf Qh5 QbR Qem QgG Qb1 Qar Qaz QbA Qa5 Qas Qaq Qbc Qad Qrr QbV Qaj Qag QN QT QJ Qaf QU QQ QG Qab Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QavC Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpN Qb5S QbpO QbpP QbpQ QbpR Qb5V QbpS.

 

Lemma Yh4i {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->
YaZ t bs pl rows n bo arr tx log builder/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,Yeo s hp directory parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YBW s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y4r s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeBu s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeC4 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(Yetz s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Full)as(sitem&SName&_&SOrder&SReady&_).
refine(Yeu6 s t hp hp directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _ SName ltac:(now rewrite Globals)SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yda s hp item b len Ready Seg)as(L&H).
apply Around;right;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes sitem)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yda s hp sitem b len SReady Seg)as(L&H).
apply Around;right;lia. }
Qed.
Theorem Yh4j input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)s ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo0 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeDU s t(YE bs)rv Ms Sk Fit Run)
as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(Yh4i s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yh4i s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yh4a u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YQ _ _ _ _ Mark Mu)as Mm.
exact(Yh4i mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QbpT.

Module QbpU.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qsr Qsd Qez Qtc QmQ Qd7 QdV Qdf Qe9 Qh5 QbR Qb1 Qar Qas Qaq Qa5 Qad Qae QcB Qf7 Qgg Qcw QBV QnR Qan Qaj Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qah.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb4M Qav8 Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpN Qb5S QbpO QbpP QbpQ QbpR Qb5V QbpS.

 

Theorem Yh4k input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YG<=w2n bs ->w2n bs<=floor ->
YnG en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnG last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,Yeo en hp directory parts records zones b len ->
w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(YuU en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeF3 input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top&Span&Final&Snapshot&_).
pose proof(Yeu8 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yeo en hp directory parts records zones b len ->
forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Ync en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Group)as(sitem&SName&_&_&SReady&SApart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true)).
{ exact(Yap _ _(proj1 witness_preserves_storage_index)(after_block_read,en)Code
(proj2 witness_preserves_storage_index)_ _ Run). }
refine(Yeu6 en last hp top directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF en last hp top _ _ _(table_lanes sitem)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(SApart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End QbpU.

Module QbpV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QEY QaA Qar Qeb Qaz QCU Qcw QiL QaB QaV Qac Qa1 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import Qav7 Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,Yl t=Yl s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F)addr rv:
mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.


Theorem Yh4l ceiling(s t:state 64 F)addr rv:
mapped s ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YewB bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YewC bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(YewD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.
End OwnedAccountLookup.
End QbpV.

Module QbpW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEY Qav7 Qav8 QaA QacS QPZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz Qcw Quw QbV Qaj Qan QcB Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qav9 Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpN Qb5S Qb5V QbpO QbpP QbpQ QbpV.

 

Theorem Yh4m input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(Yh4l bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yn8 en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd8T input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yh4k input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QbpW.

Module QbpX.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav9 QEY Qs7 Qqd Qfd QDG Qau Qez QaA QAn Qbp QacS Qar Qb1 Qaz QbV Qaj Qan QbL Qac QgB Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Import QavA Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Theorem Yh4n input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YewB HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yh4m input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yn8 b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(Ygrb start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YHg b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeuP b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End QbpX.

Module QbpY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavA QEY QavC Qtc QSJ Qez QaA Qa8 QYN Qf8 QacS Qar Qaz QbV Qaj Qan Qfd QgB Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).

Import QavD Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Theorem Yh4o input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
(forall a,Ykt dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YSK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YewB HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(Yh4n input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yh4j input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd9Q input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YeuC post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QbpY.

Module QbpZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q63 Qac7 QavG QacS QcW QaA Qb1 Qar Qez Qdf Qje QdV Qh5 QmQ Qtc Qe9 Qd7 QkI QS1 Qcj Qbb Qbd Qbs QaW Qcl Qbt Qas Qa5 Qb2 Qaq Qad Qae QaH QVW Qib QqZ Qdo QaS Qah QbR Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QavH Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qah.entry_ok k YeGe)(functions guestAst) &&
keeps_key k YeGe delegated_warm)
[strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh4p {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd8H s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd8G s t child tab key M K Ev Frame Run)
as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGk(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yap _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,YB b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(Yd8a s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeGd s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:YaZ s bs pl rows n bo arr tx log builder)
by(exact(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdP s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(YpQ s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybl _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YeBz s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))
as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yeo s hp directory segments records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Ync s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads)b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfF s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yha _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads)item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix)hp old fresh Hp Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(SIndexName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))
by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:YaB t top sitem).
{ pose proof SReady as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfF s t hp top _ _ _(table_lanes sitem)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yha _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Ypj s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(Yetv s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold Yo in H';unfold Yo in Top;
rewrite Top in H';injection H' as<-;
destruct(YpQ t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yeu6 s t hp top directory segments segments records zones ceiling item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End QbpZ.

Module Qbpa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavE Qez Qb1 Qar Qs7 Qtc QaH QZ Qks Qap Qbn QbR QKg Q8W QVW QacF Qac9 Qabz QbG Qjs Qac4 QtT Qbc Qac Qaa QJ Qaf QQ QG QN QT QavI QcW Qb2 QaA QY Qad Qae QQb Qbi QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QavJ Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Definition Yh4q {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=
exists gate ended,
reached Ywi s Yfh gate/\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaU gate bs tx msg fence first owns/\
evaluate(Yfh,gate)=(Ydt raised rv,ended) /\
((raised=false/\Yd8e gate ended gate false rv/\
YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/exists end_arm key stop copied last,
reached Yfh gate Ykm copied/\
evaluate(Ykm,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaU copied bs tx msg fence first(Yah owns key stop) /\
YaZ copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan copied msg 152 first/\Ydc copied child msg/\Yd8e gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,
reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaU warmed bs tx msg fence first(Yah owns key stop) /\
YnG warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End Qbpa.

Module Qbpb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QavJ QacA Q5q QtT Qtc Qs7 QaA Qb1 Qar QcW QacS Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QavO Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ Qbpa.

 

Theorem Yh4r {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Yh4q s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaU(Yl t)bs tx msg fence first owns).
rewrite Exit;exact(Yd8j gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykm,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8i copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yo last h)by(unfold Yo;rewrite Globals;exact Ptr).
pose proof(proj2(YeuP copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YeuC last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qbpb.

Module Qbpc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavA QavC Qtc QSJ Qa8 QYN Qf8 Qavk QES QnS Qrr Qby Qav9 Qs7 Qqd Qfd QDG Qau QAn Qbp QbL QgB Qavj QEY Qav7 Qav8 QaA QacS QPZ Qez Qsr Qsd Qd7 QdV Qdf Qb1 Qh5 Qe9 Qaz Qcw Quw QbV Qaj Qan QcB Qai QaB Qaf Qab Qaa Qb5 Qavi Qavb Qf7 Qgg QaM Qbs Qcl Qa1 Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qavl Qavk Qavj QES Qcl Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
 
Theorem Yh4s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
Ydi(Ybq bs pl rows n log bo arr builder tx)tx base bytes ->YB base bytes a ->
(w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Y4r entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd7l u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qbpc.

Module Qbpd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qac8 QavF QavH Qtc Qs7 QaA QcW QacS Qar Qap QaH QVW QtT Qez Qad Qb2 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import QavI Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Parameters.
Import Qaq Qap QJH QZ QbpR QbpZ QaiS Qac5 Q63.
 
Lemma Yh4t {F}(s:state 64 F)bs tx msg fence first owns child a off:
YaU s bs tx msg fence first owns ->YH child ->YB tx 72 a ->off<=280 ->
a<>(child+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(Lo&Hi&_)(In1&In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof YeVO;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbpd.

Module Qbpe.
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
Import QavD QEY Qtc Qac4 QacF QBJ QVW QtT QaA QbG Qar QcW Qb2 Qaz Qf8 Qa8 QbV Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavK Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ QbpY.
Import words.
Import QavJ QavK QavL QavE QZX Qac9 Qabz Qac4 QVW QbZ Qbn Qf8 Qjs QaA QcW QbG Qar Qa8 Qaz QbV Qaj Qau QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavM Qb4J Qb4Q Qb4R Qb4U Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ Qbpa Qbpc Qaq Qap QJH QZ Qbpd QEY Qae Qtc Qb4V Qcl Qbs QacU QacC Q5q.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Lemma Yh4u {F}(s:state 64 F)bs tx msg fence first owns a off:
YaU s bs tx msg fence first owns ->YB tx 72 a ->off<=176 ->
w2n a<scratchStart/\a<>(msg+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(In1&In2)Off.
pose proof YeVO;pose proof(w2n_lt(Yz:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
Qed.
Lemma Yh4v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segs&recs&zns&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End Qbpe.

Module Qbpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QmF Qbz QZ QcW QavR Q8W QKg QacA Qac9 QtT Qjs QavE QY Qad Qaq.
Lemma Yh4w {F}(s t:state 64 F)msg:
(forall i:N,152<=i<=160 ->Yj t msg i=Yj s msg i) ->
Ybz s msg ->Ybz t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(Yj t msg 152)) /\w2n(theWord(Yj t msg 152))+88<=w2n(theWord(Yj t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.

Lemma Yh4x {F}(s t:state 64 F)rv bs tx msg fence first owns:
mapped s ->Ya s(strlit "msg")msg ->YaU s bs tx msg fence first owns ->
evaluate(Ywi,s)=(Ydt true rv,t) ->
Ybz s msg ->Ybz t msg.
Proof.
intros M Msg Group Run Order.
destruct(Yd88 _ s s t msg rv(proj1 M)(reached_root Yd46 s)Msg Run)
as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaU gate bs tx msg fence first owns).
{ change(YaU(Yl gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(YG8 gate ended true rv bs tx msg fence first owns Mg Gate Eval)
as[(Bad&_)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykm,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8i copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
change(Ybz(Yl t)msg);rewrite Exit,End.
refine(Yh4w gate last msg _ _).
- intros i R;unfold Yj;rewrite Memory;apply Keep;left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- change(Ybz(Yl gate)msg);now rewrite Frame.
Qed.

Lemma Yh4y {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
YaU h bs tx msg fence first owns ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
Ybz h msg ->Ybz t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(YeGu start h t lower child msg rv[]eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_&Words).
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
change(w2n hp<=scratchStart)in Hi.
apply Yh4w;intros i R;unfold Yj;apply Words.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbpf.

Module Qbpg.
Import Qbpf QmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnS QBS Qez Qb1 Qar QBA Q5X Qf8 Qjs QL8 Qnk QiB Qap QaH Qbn QbV Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QSJ QavD QEY QacS Qtc QZ QlI Qks QiW QAN Qce Qah QcW Qa8 Qcl Qbi Qgm Qb2 Qaq Qbt.
Open Scope N_scope.
Import Qb4n Qb4t Qb4Y Qaq.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import QavE Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ QbpY.

 

 
Theorem Yh4z input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfV s msg bs ->Ydc s child msg ->Ygb s(child+n2w 168)%w ->
Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Ydt raised rv,t) ->lower<=clock t ->
exists post last YIl,
reached YaI s Ywi post/\
evaluate(Ywi,post)=(Ydt raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIl/\
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan post msg 152 first/\Ydc post child msg/\
YaU post bs tx msg fence first owns/\
(Ybz s msg ->Ybz post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycf s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YD7 raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEu s msg bs Inputs)Run)
as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
Ywi,call)=(Ydt raised rv,end_))in R.
destruct(YEw raised YaI s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (YhN(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaU ent bs tx msg fence first owns).
{ change(YaU(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycy ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YnG ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YeuC s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yh4o input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaU post bs tx msg fence first owns).
{ change(YaU(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yn8 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YeuC ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(YeuA _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(Yeup input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia)Addr U P Call Cut)as(_&TxK).
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykt s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybz s msg ->Ybz post msg).
{ apply Yh4w;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yak _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Ytu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qbpg.

Module Qbph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qac8 QavF QavH Qtc Qs7 QaA QcW QacS Qar Qap QaH QVW QtT Qez Qad Qb2 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import QavI Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Parameters.
Import Qbpd Qb4Y Qb4a Qb4t QavG Qbb QaW QaA Qbt Qas QaQ Qbd Qaq Qap QJH QZ QbpR QbpZ QaiS Qac5 Q63.
 
Theorem Yh50 {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 first ->Yan copied msg 152 first ->
YaU copied bs tx msg fence first owns ->
YnG copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
YnG warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yn8 copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd8b copied last child first key bs tx msg fence first owns
(fun s=>YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(YeuP copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yh4f s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh4t s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(Yh4t s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(YeuO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(YeuO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yh4p s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd8H s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeGd s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybl s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybl s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yj s msg 152=Word(Yx w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yx q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YeuI _ _(Yx q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qbph.

Module Qbpi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavE Qez Qb1 Qar Qs7 Qtc QaH QZ Qks Qap Qbn QbR QKg Q8W QVW QacF Qac9 Qabz QbG Qjs Qac4 QtT Qbc Qac Qaa QJ Qaf QQ QG QN QT QavI QcW Qb2 QaA QY Qad Qae QQb Qbi QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QavJ Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qbpa Qbpd Qbph Qb4Y Qb4t Qaq.
 
Definition Yh51 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=
exists gate ended,
reached Ywi s Yfh gate/\(forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaU gate bs tx msg fence first owns/\
evaluate(Yfh,gate)=(Ydt raised rv,ended) /\
((raised=false/\Yd8e gate ended gate false rv/\
YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/exists end_arm key stop copied last,
reached Yfh gate Ykm copied/\(forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Ykm,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaU copied bs tx msg fence first(Yah owns key stop) /\
YaZ copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan copied msg 152 first/\Ydc copied child msg/\Yd8e gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,
reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaU warmed bs tx msg fence first(Yah owns key stop) /\
YnG warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem Yh52 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydc s child msg ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->
YaU s bs tx msg fence first owns ->
evaluate(Ywi,s)=(Ydt raised rv,t) ->
Yh51 s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yh51.
change(evaluate(Yd46,s)=(Ydt raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd46 s Yfh gate/\
Ya gate(strlit "msg")msg/\Yl gate=Yl s/\
evaluate(Yfh,gate)=(Ydt raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd88|eapply YJy];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaZ(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YeuC s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydc gate child msg).
{ change(Ydc(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaU gate bs tx msg fence first owns)
by(change(YaU(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YG8 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQb.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeuP gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKv gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(Yeum gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yh50 copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrN hp stop owns Al Room).
Qed.
End Qbpi.

Module Qbpj.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import QgD Qaq QcW Qbb QfZ Qas QaW.
 
Theorem Yh53 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YaU s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaU t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YB tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczL s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YB tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(Ybl s tx tx_rows fresh row' Tx InR)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset row')=Word(Yx q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(Yx q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczl s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Yczr pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Yczs(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Yczs old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Yczt t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qbpj.

Module Qbpk.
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

Import Qauv Qbpj Qb4Y Qb4X QgD Qaq Qb1 Qbb QaW Qbd.
 
Lemma Yh54 {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:
YaZ s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[YaF]) ->
List.In j[16;32;48;64;24;56] ->Yj s bs(record_offset row)=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ir Ij Ga Gb Eq;subst b.
destruct(Ybl s bs _ old row Bl Ir)as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Itx&Or).
destruct(Ybl s tx tx_rows fresh r Tx Itx)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yj s bs(record_offset row)=Word(Yx q))in Gq.
change(Yj s tx(record_offset r)=Word(Yx q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YeuI _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yh55 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaF]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
(block=false ->List.In(record_offset row)[8;40]) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
Yf7 t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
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
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(Yh53 s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yh54 s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(Yh53 s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(YeuG s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables&Words&Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(YeFs s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run)).
Qed.
End Qbpk.

Module Qbpl.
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

Import QEY Qavh Qbpk Qb4Y.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Local Abbreviation CBefore:= (YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem Yh56 ceiling(s t:state 64 F)addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YD1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))
by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(Yh55 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun _=>or_introl eq_refl)Body)
as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YD1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem Yh57 ceiling(s t:state 64 F)addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YD1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))
by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(Yh55 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun E=>False_ind _(Bool.diff_true_false E))Body)
as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YD1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qbpl.

Module Qbpm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QEY QaA Qar Qeb Qaz QCU Qcw QiL QaB QaV Qac Qa1 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import Qav7 Qavh Qaq Qbpl Qb4Y Qb4t Qavi.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem Yh58 ceiling(s t:state 64 F)addr rv:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last/\forall a,YB tx 72 a \/journal_header en tx a ->memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
CBefore ceiling t/\forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_) &_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,YB tx 72 a \/journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)
by(intros u a Pu Ha;exact(Yeuo u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\ P u)
_ _ _ s t addr rv M(conj Cat(fun _ _=>eq_refl))Q Addr _ Run).
- intros u v Frame[Cu Pu];split;[exact(YD1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(Yl v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu[Cu Pu]Query Key Mark.
destruct(Yh56 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu[Cu Pu]Query Key Mark.
destruct(Yh57 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here[Cu Pu]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End Qbpm.

Module Qbpn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavA QavC Qtc QSJ Qa8 QYN Qf8 Qavk QES QnS Qrr Qby Qav9 Qs7 Qqd Qfd QDG Qau QAn Qbp QbL QgB Qavj QEY Qav7 Qav8 QaA QacS QPZ Qez Qsr Qsd Qd7 QdV Qdf Qb1 Qh5 Qe9 Qaz Qcw Quw QbV Qaj Qan QcB Qai QaB Qaf Qab Qaa Qb5 Qavi Qavb Qf7 Qgg QaM Qbs Qcl Qa1 Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK Q8e Qb1 Qaz QAI Qbpc Qbpm Qb4o QgG QZ Qaq Qb4n Qb4t Qb4Y Qb4Z Qad Qavl Qavk Qavj QES Qcl Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
 
Theorem Yh59 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(Yh58 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yn8 en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(Yn8 en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(Yeue input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(Yeun input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(Yd8T input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeGU input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem Yh5A input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YD1 HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\forall a,YB tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(Yh59 input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\(forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t/\forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yn8 b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(Yeum b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group
(Yeuo b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1&H1&_&Hi1).
unfold Qad.Yo in Ptr,H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
split.
- exact(YHg b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeFf b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.

Theorem Yh5B {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Y4r entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yeuf u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep&Hd).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j&tb&Ij&Gj&Ca).
destruct(YeuM s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold YU in Sep.
pose proof G as(hg&og&fg&Hg&_&_&_&TxG&_).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in*;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hg);lia);unfold buf in*;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.

Theorem Yh5C input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YD1 HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh5A input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo0 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh4s code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh5B code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yeuo code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qbpn.

Module Qbpo.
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
Import QavD QEY Qtc Qac4 QacF QBJ QVW QtT QaA QbG Qar QcW Qb2 Qaz Qf8 Qa8 QbV Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavK Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ QbpY.
Import words.
Import QavJ QavK QavL QavE QZX Qac9 Qabz Qac4 QVW QbZ Qbn Qf8 Qjs QaA QcW QbG Qar Qa8 Qaz QbV Qaj Qau QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavM Qb4J Qb4Q Qb4R Qb4U Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ Qbpa Qbpe Qbpn Qb4Y Qbpc Qaq Qap QJH QZ Qbpd QEY Qae Qtc Qb4V Qcl Qbs QacU QacC Q5q.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Theorem Yh5D input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yah base key stop in
YSK bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\
evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YSK bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)
as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrN key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YewB bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(Yh4o input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh5C input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yh4v _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YewB bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qbpo.

Module Qbpp.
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
Import QavD QEY Qtc Qac4 QacF QBJ QVW QtT QaA QbG Qar QcW Qb2 Qaz Qf8 Qa8 QbV Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavK Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ QbpY.
Import words.
Import QavJ QavK QavL QavE QZX Qac9 Qabz Qac4 QVW QbZ Qbn Qf8 Qjs QaA QcW QbG Qar Qa8 Qaz QbV Qaj Qau QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavM Qb4J Qb4Q Qb4R Qb4U Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ Qbpa Qbpo Qbpi Qb4u Qb4a Qbpe Qbpn Qb4Y Qbpc Qaq Qap QJH QZ Qbpd QEY Qae Qtc Qb4V Qcl Qbs QacU QacC Q5q.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Theorem Yh5E input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Ywi post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Yh51 post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaU ended bs tx msg fence first base/\
YnG ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJI post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch Yfz s ->
YaU s bs tx msg fence first base ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),last) ->
YaU ended bs tx msg fence first base/\
YnG ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJI s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yh4h dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaU(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YeuC last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh4u s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh4u s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuN s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YRH start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&
Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJJ post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yh5D input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yh4g dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJI done_ tail tx).
{ intros a H0.
pose proof(YAL done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh4u done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuN done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh4t done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAL tail bs tx msg fence first owns base Cover AfterTables).
+exact(YeuC tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJJ post gate ended tx Fit TxGate(YJJ gate copied ended tx Fit TxCopied(YJJ copied warmed ended tx Fit TxWarm
(YJJ warmed done_ ended tx Fit TxDone(YJJ done_ tail ended tx Fit TxTail(YJJ tail end_arm ended tx Fit(Yeuq tail end_arm tx Frame)K1)))))).
Qed.
End Qbpp.

Module Qbpq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QavJ QacA Q5q QtT Qtc Qs7 QaA Qb1 Qar QcW QacS Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa QavO Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ Qbpa.
Import Parameters.
Import QavQ QavR Qaus Qtc Qs7 QaA Qb1 Qar QbR Qai QaF QadK Qdk QBD Qae Qad Qap QZ QcW Qa3 ProtectedGlobal Qah QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Import QavS Qb4V Qb5R Qb5T Qb5U Qb5V.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QavD QacF QBJ QtT Qb2.

Import QavJ QavK QavL QavE QZX Qac9 Qabz Qac4 QVW QbZ Qbn Qf8 Qjs QaA QcW QbG Qar Qa8 Qaz QbV Qaj Qau QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavM Qb4J Qb4Q Qb4R Qb4U Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbib QbpN Qb5S Qb5V QbpO QbpP Qbpa Qbpc Qaq Qap QJH QZ Qbpd QEY Qae Qtc Qb4V Qcl Qbs QacU QacC Q5q Qbpb QbpQ Qbpe QavR Qbpi Qb4u Qb4a Qb4Y.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Lemma Yh5F {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
Yh51 s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
Yh4q s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate&ended&Here&_&Exit&Name&First&Warm&Guard&Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm&key&stop&copied&last&At&_&Tail&End&Addr&Al&Room&Group&Block&Catalog&Slot&Handle&Back&W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed&fin&R&E&Fr&K&T&C&_).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem Yh5G {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Yh51 s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
(YaU t bs tx msg fence first owns/\ YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ YJI s t tx.
Proof.
intros Cover M Copy.
split;[exact(Yh4r s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
Cover M(Yh5F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate&ended&Here&TxGate&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&TxCopied&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykm,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8i copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YJJ s gate t tx Fit TxGate(YJJ gate copied t tx Fit TxCopied(YJJ copied last t tx Fit(Yeur copied last tx Memory)_))).
exact(Yeuq last t tx(eq_trans Exit End)).
Qed.
Theorem Yh5H {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
YaU h bs tx msg fence first owns ->
YnG h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
YaU t bs tx msg fence first owns/\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJI h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeGt start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeGu start h t lower child msg rv Yh4e cleanup_checks_catalog_pair
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros a[In|Ha];[destruct(Yh4u h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo&Ne);exact(Words a Lo Ne)|]].
2:{ destruct(YeuN h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc&Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(YewG h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbpq.

Module Qbpr.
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

Import Qav5.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavw Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qaq Qc1 Qbpe Qbpg Qbpi Qbpp Qbpq Qb4u Qb4Y.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->YJI m x tx.
End Qbpr.

Module Qbps.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Q90 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaq Qc1.
 
End Qbps.

Module Qbpt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Q90 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb4t Qb4Y Qad Qaq Qc1 Qbps.
 
End Qbpt.

Module Qbpu.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qcw QrN Qts Qaz0 Qaz3 Qah Qa9 QY QazD QayQ Qw2 QdS QcF Qd2 QaW QaC QeE Qbk QcN QaH QaQ QfC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j.

 

Import Qb4m Qb4s Qb4t Qb4Y Quw Qaq Qc1 QQl Qf7 Qgg.
 
Lemma Yh5I {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
YT0 s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&sg&rc&zn&A&B& (C&_) &E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem Yh5J input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
(w2n log+YJ<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p/\Yj ready tx(record_offset spec)=Word p/\ Yd6 ready p/\Yan ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\
reached body sys Yla ready/\
evaluate(Yla,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YT0 ready bs pl rows n bo arr tx log buf cell directory floor/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yeud start sys fin true lower bo arr pl rows n bs cell rv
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
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YQ8 true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeGD start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM&oM&fM&HM&_&HighM&_&TxM&_).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed:
(YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YT0 post bs pl rows n bo arr tx log buf cell directory floor) /\
(memory post target=memory sys target/\forall a,YB tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(Yeul bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target/\forall a,YB tx 72 a \/journal_header mid tx a ->memory st a=memory mid a)D Out
(Yn _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(Yeuo x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H)end)) (conj FreshWord(fun a _=>eq_refl))_ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
split;[exact(eq_trans(YeGE input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite<-(proj2 Seen a0 H0).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(Yeun input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia)U P Witness WTime a0
(Yeuo u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(YEf input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YjQ u finish a0 res(YP _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime). }
destruct Observed as(Done&SeenPost&TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YebP ent post _(proj1 Mm)Call).
exact(Yebg sys mid(YP _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YQ8 true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YNr start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeYH start sys mid M Base FreshSite Fresh)
as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YebO ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbE))).
rewrite(YebO ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(Yebs bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl
(conj Group(Yh5I mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbnY mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact JournalName|];
split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as<-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qbpu.

Module Qbpv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Q90 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb4t Qb4Y Qad Qc1 Qbps.
 
Import Qayx QaC Qts QcN QaW QaQ Qayw QZ Qaq Qbpu.
Local Example system_constructor_rollback_globals_h:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh5K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj wrapper tx 32=Word address/\Yan wrapper address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p/\Yd6 wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yaj bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YnG wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yh5J input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready&extlast&tx&log&buf&directory&floor& (LogOrder&Journal&Cap&Headers&Zero) &JournalName&TxReady&Ready&Ext&Exit&Cl&_&
Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7g YF9 Yla Yhe ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(Yeum ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group
(Yeuo ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1&Hp1&_&Hi1).
unfold Qad.Yo in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as<-;exact Hi1. }
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczO input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeuB ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeuP ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZP _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvH sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbE start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p/\Yj wrapper tx(record_offset spec)=Word p/\Yd6 wrapper p/\Yan wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YebI ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in*;rewrite Keep;[exact Slot|pose proof(YMT spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yd6 in*;rewrite KeepField by lia;exact Root|split].
+rewrite Dom;exact(proj1 Count).
+rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
split;[exact JournalName|];
split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qbpv.

Module Qbpw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbv QEg QuJ QmW Qi1 QdN QmI QrA QAW QYe Qi2 Qfk QaY QaN QaB Qfu Qam Qbi Qad Qbp QbR QjP QaV QaL QcK QPA QY QQb QU Qab QZ Qav Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qauq Qts Qah.

Example wrapper_catalog_globals_keys8:
forallb(fun k=>forallb(Qah.entry_ok k YdNi)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yh5L {F}(s t:state 64 F)msg ptr packet:
code s=Yi ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybf s YkP post/\Yl post=Yl mid/\
Ya post(strlit "out")packet/\evaluate(YkP,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\
table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)
as(route&last&Path&Visit&Slots&E).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQC(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeFh route last packet msg(YP _ _ C _ _ Visit)Out Arg
(Yd0T route last msg ptr _ Arg Read Low E)E)
as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(YjO _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAJ s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YLG s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(Yn _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yo en stop)
by(change(Yo(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)
by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YAO key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbD _ _ _ _ Full).
- exact(QQb.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(Yn _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qbpw.

Module Qbpx.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qauu Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QacS QaA Qs7 Qtc QEY QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import Qauw Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ.

 

Import Qaur Qaq QZ.

 
Import Qbpw Q6H Qts.
 
Theorem Yh5M {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YMi s tx log address ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YMi en tx log address/\
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
YaU en bs tx msg fence first(Yah owns packet stop) /\
YnG en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaU mid bs tx msg fence first(Yah owns packet stop) ->
YnG mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU t bs tx msg fence first(Yah owns packet stop) /\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh5L s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room
&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeuP s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Yczv s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YebJ s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeFk post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaU post bs tx msg fence first(Yah owns packet stop)).
{ change(YaU(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(YeuC mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh4X post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaU(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(YeuC last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbpx.

Module Qbpy.
Import QmF.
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
Import Qaq Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qav0 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL.

 

Import Qbps Qc1 Qbp Qad.

 
Import Qbpt Qb4Y.
 
Import Qbpv Qbpx Q6H Qts QaC.
Theorem Yh5N input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMi process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ybz process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
YnG process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
(YaU mid bs tx msg fence first owns ->
YnG mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU returned bs tx msg fence first owns/\
YnG returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yh5K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yexd input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8s input ctxt s0 k call msg lower D Full U P Time Msg)
as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7t input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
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
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh5M wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(YeuC call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)
as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(Y49 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qad.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qad.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YBY wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOx wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0h wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YgX process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaO _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(Yrj wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qbpy.

Module Qbpz.

Import Qav2 Qary Qac2 QaA Qac1 Qbz Qnc Qkg Qau QA4 Qfd QjP Qks Qbp Qae QZ Qad QNE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab Qav3.
Local Opaque evaluate Yi.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.

 
Definition Y3k:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].

Example opening_catalog_names_kept_jstor:forallb opening_group_key Y3k=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yh5O input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last/\Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ydc after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgF _ _ _ _ process_open_site _ _ _ _ _(reached_root Ych s)Run)as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(YjO _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y9X L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YA5 _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1p input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3V s b msg Path Msg)as(Bm&Mem).
destruct(YXI input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YWn e mid _ Body)as Spent.
pose proof(Y3l start e(lower+1)M(Yae _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YGM e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(Ybpd e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ych s root_open b)in Steps.
assert(Keys:forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbG key _(Ybx key 10)Yfs Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHs _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd8Q input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.

Lemma Yh5P input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaZ s bs pl rows n bo arr tx log builder ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\YaZ after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcV s bs pl rows n bo arr tx log builder msg fence first ->Ydc after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(Yh5O input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)
as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:YgX after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y49 s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd8R s bs tx msg fence first _ Warm)]].
Qed.
End Qbpz.

Module Qbq0.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qez Q5q Qaut QcW QacS Qb1 Qar Qs7 Qtc QaH QZ QaA Qad Qbp Qks Qe3 Qr6 QdQ Qmb Qfc QaL QBA QbR Qai QaB Qac QU QY Qaj QN QT QJ Qaf QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qav4 Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qbpz Q6H Qts.
 
Theorem Yh5Q input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaU s bs tx msg fence first owns ->
YfV s msg bs ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YMi s tx log address ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
YMi after tx log address/\
reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\YlX after frame/\Yj after frame 112=panSem.Word msg/\
YgX after msg te/\Ydc after frame msg/\YfV after msg bs/\
YaZ after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaU after bs tx msg fence first owns/\
YnG after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YAL s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yh5P input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)
as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YOx s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y0h s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(Yag true)=FLOOKUP(globals s)(Yag true))
by(apply Keys;cbn;tauto).
pose proof(Yew9 s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:YMi after tx log address).
{ apply(YebJ s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem Yh5R input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaU s bs tx msg fence first owns ->
YfV s msg bs ->
YnG s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YMi s tx log address ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
YMi after tx log address/\
reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\YlX after frame/\Yj after frame 112=panSem.Word msg/\
YgX after msg te/\Ydc after frame msg/\YfV after msg bs/\
YaZ after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaU after bs tx msg fence first owns/\
YnG after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(Yh5Q input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address
D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after&last&Kept&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qbq0.

Module Q49.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QDQ QWn Qaut QcW QbR Qtc QaA Qb1 Qar QacS QaF Qbp Qad Qfc QaL QQb Qag Qaa Qac Qbi QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Import QavN Qb4V Qb5R Qb5T Qb5U Qb5V QeE Qah QG QbV Qaa QJ.
 
Theorem Yh5S {F}(after finish final:state 64 F)child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YBD false after finish final(ValWord child) ->
YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
YaU finish bs tx msg fence first owns ->
YnG finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached Yax after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
YF launch child/\
YaU launch bs tx msg fence first owns/\
YnG launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish/\globals launch=globals finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbD _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QQb.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YewF finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(Yag false))Names)
(f_equal(fun g=>FLOOKUP g(Yag true))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.

Lemma YRI {F}(start out x y:state 64 F)p q:
code start=Yi ->reached QG.entry_call start Yas out ->reached Yas out p x ->reached Yas out q y ->
FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(YP _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split.
- rewrite(proj2(Yak _ _ CJ Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yak _ _ CJ Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
- rewrite(proj2(Yak _ _ CC Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yak _ _ CC Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
Qed.
End Q49.

Module Qbq1.
Import Qbpf QmF.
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

Import Qav5.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavw Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qaq Qc1 Qbpe Qbpg Qbpi Qbpp Qbpq Qb4u Qb4Y.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->YJI m x tx.
Import Qbpy Qbq0 Q49 Qb4y Qn1 QaB Qbi Q6H Qts QaC QbV.
Theorem Yh5T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMi process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
fresh_keep_h sys process tx/\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ybz process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
YnG process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
YMi after tx log address/\fresh_keep_h sys after tx/\
Ya after(strlit "msg")msg/\Ybz after msg/\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys Yfc before/\Ya before(strlit "out")packet/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj after msg 24=Word target/\memory after target=memory sys target/\
system_builder_geometry sys bs tx arr buf floor/\
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,Yl mid=Yl tailfin/\Yl before=Yl returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(YBD false after after tailfin(ValWord child) /\
YaZ after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yax after prepared launch/\YF4 launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaU launch bs tx msg fence first owns/\
YnG launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/exists raised dispatch ended val finish post end_ YIl,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yax after YaI dispatch/\
YnG dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan dispatch msg 152 first/\
reached YaI dispatch Ywi post/\
evaluate(Ywi,post)=(Ydt raised val,end_) /\
Yl ended=Yl end_/\Yl finish=Yl ended/\
YBD raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIl/\
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnG post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\
Ydc post child msg/\
YaU post bs tx msg fence first owns/\
Yh4q post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns/\
(raised=false ->
YaU finish bs tx msg fence first owns/\
YnG finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch/\YF4 launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaU launch bs tx msg fence first owns/\
YnG launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
YaU tailfin bs tx msg fence first owns/\
YnG tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Ybz tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qc1.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(YQ8 true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(YaD Qc1.fresh_tx_call _ _ _ _ eq_refl R0)as(m&Fm&_);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ych process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh5R input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)
as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0&o0&f0&w0&_&_&_&_&TF0&FM0&_);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG&oG&fG&HG&_&_&_&TxG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
pose proof AFields as(_&_&AZ&AJ&AC&_).
assert(WarmA:Ybz after msg).
{ change(w2n msg+176<=w2n(theWord(Yj after msg 152)) /\w2n(theWord(Yj after msg 152))+88<=w2n(theWord(Yj after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(Yn _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(Yh4Y after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(Yh5S after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)
as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory&LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:Yeuz launch log).
{ destruct(YRI start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yeuz;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:YF4 launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yev0 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbD _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
split.
- unfold dispatch_startup_fields,Yj in*;now rewrite Memory.
- right;now rewrite Memory. }
right.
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
destruct(Yh4z input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)
as(post&end_&YIl&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost&KeepOrder&TxRecip).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(YJJ m after post tx Fit(TxAfter m Fm)(YJJ after dispatch post tx Fit(Yeur after dispatch tx _)TxRecip)).
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh52 post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
YaU finish bs tx msg fence first owns/\
YnG finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch/\YF4 launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaU launch bs tx msg fence first owns/\
YnG launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(Yh5E input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final&TxEnded).
assert(TablesFinish:YaU finish bs tx msg fence first owns).
{ change(YaU(Yl finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YeuC ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yl finish));rewrite End;exact(YQ _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yl finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbD _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yl finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QQb.reached_byte_order _ _ _ _ Dispatch). }
destruct(Yh5S after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory&LNames).
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YAL dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yan dispatch child 112 msg).
{ split;[exact(Ycf dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd9n input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)
as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yj dispatch msg 104=Yj after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yj in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
assert(LJ:Yeuz launch log).
{ destruct(YRI start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yeuz;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YJJ m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:YF4 launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yev0 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbD _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YJJ m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yj dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(YdbY input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first target D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
YaU tailfin bs tx msg fence first owns/\
YnG tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Ybz tailfin msg/\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(Yh5G post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as((Tables&Bound) &TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaU handler bs tx msg fence first owns).
{ change(YaU(Yl handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YeuC end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)
by(change(YF(Yl handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaO _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(Yh5H start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child)owns Cover M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)
as(AfterHandler&AfterCatalog&TxH).
split.
- change(YaU(Yl tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(YeuC done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:Ybz dispatch msg).
{ apply(Yh4w after dispatch msg);[|exact WarmA].
intros i _;unfold Yj;rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh4x post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue
(KeepOrder OrderD))as OrderE.
assert(OrderH:Ybz handler msg).
{ change(Ybz(Yl handler)msg);now rewrite FromCode. }
change(Ybz(Yl tailfin)msg);rewrite EndTail.
exact(Yh4y start handler done_ lower child msg(ValWord child)bs tx fence first owns
M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup Handler OrderH). }
intros m Fm;exact(YJJ m post tailfin tx Fit(TxPost m Fm)(YJJ post end_ tailfin tx Fit TxE
(YJJ end_ handler tailfin tx Fit(Yeuq end_ handler tx FromCode)(YJJ handler done_ tailfin tx Fit TxH(Yeuq done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,YIl;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(Yh5F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qbq1.

Module Qbq2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qauu Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QacS QaA Qs7 Qtc QEY QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import Qauw Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ.

 

Import Qaur Qaq QZ.

 
Import Qbpw Q6H Qts.
 
Import panProps.
Import finite_map.
Import Qauu QFF Qa3 QmW.

 
Theorem Yh5U {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
YnG s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YMi s tx log address ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YMi en tx log address/\
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
YaU en bs tx msg fence first(Yah owns packet stop) /\
YnG en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaU mid bs tx msg fence first(Yah owns packet stop) ->
YnG mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU t bs tx msg fence first(Yah owns packet stop) /\
YnG t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory t a=memory mid a) /\
memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh5L s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room
&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeuP s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Yczv s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YebJ s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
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
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeFk post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaU post bs tx msg fence first(Yah owns packet stop)).
{ change(YaU(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(YeuC mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh4X post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaU(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(YeuC last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbq2.

Module Qbq3.
Import QmF.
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
Import Qaq Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qav0 Qb4J Qb4Q Qb4R Qb4S Qb4T Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL.

 

Import Qbps Qc1 Qbp Qad.

 
Import Qbpt Qb4Y.
 
Import Qbpv Qbpx Q6H Qts QaC Qbpy Qbq2.
Import finite_map.
Import QFF.

 
Theorem Yh5V input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMi process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ybz process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
YnG process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
(YaU mid bs tx msg fence first owns ->
YnG mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU returned bs tx msg fence first owns/\
YnG returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yh5K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yexd input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8s input ctxt s0 k call msg lower D Full U P Time Msg)
as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7t input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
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
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh5U wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(YeuC call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)
as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish&TxKeep&KeepAll).
pose proof(Y49 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qad.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qad.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YBY wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOx wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0h wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YgX process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaO _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(Yrj wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qbq3.

Module Qbq4.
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
Import Qbpr.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qav5 Qavw Qavx Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qaq.

 
Import Qbq1 Qbpy Qb4y Q6H.

Import Qbq3 Qbq2.
Import finite_map.
Import QFF.

 
Theorem Yh5W input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child before packet,
reached body sys Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys Yfc before/\Ya before(strlit "out")packet/\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YaU mid bs tx msg fence first owns ->
YnG mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU returned bs tx msg fence first owns/\
YnG returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(Yh5T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(Yh5V input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&_&Dom&Byte&Keep&KeysR) &Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(Yl before)=memaddrs(Yl tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(Yl before)=be(Yl tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(Yl before)a0=memory(Yl tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qbq4.

Module Q6X.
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
Import Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QeB QbE QQ Qav QbK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QbE QaP Qbx Qax Qdi Qdn QaY Qbl.

 
Import QKd QbO QJb.

 
Example inc_closed:forallb(YaG YIV sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],Seq a b=>YIV p&&excludes_site YIV sys_allowed a&&excludes_site YIV sys_allowed b
|seq_first::r,Seq a b=>negb(YIV p) &&excludes_site YIV sys_allowed b&&inc_check r a
|seq_second::r,Seq a b=>negb(YIV p) &&excludes_site YIV sys_allowed a&&inc_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(YIV p) &&inc_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(YIV p) &&sys_allowed f&&inc_check r b
|_,_=>false end.
Definition Yh5X:=spine_route YIV(Yh guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check Yh5X(Yh guestFn_process_unchecked_system_transaction)=true/\
route_distinct Yh5X(Yh guestFn_process_unchecked_system_transaction)=true/\YIV Yfc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yh5Y {F} ds:forall p(s w:state 64 F)q,inc_check ds p=true ->code s=Yi ->reached p s q w ->YIV q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(Yfb _ _ _ _ C Step)as Ct.
inversion Step;subst;
match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Yfb _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem YF3 {F}(sys w1 w2:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc w1 ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk&Dst&Mk).
exact(Yef4 _ _ _ _ _ _ C Dst(Yh5Y _ _ _ _ _ Chk C R1 Mk)(Yh5Y _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Q6X.

Module Qbq5.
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
Import Qbpr.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qav5 Qavw Qavx Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qaq.

 
Import Qbq1 Qbpy Qb4y Q6H.

Import Qbq3 Qbq2.

Import Q6X QVA QbnM.
Import finite_map.
Import QFF.

 
Theorem Yh5Z {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):
code sys=Yi ->
reached body sys Yax after ->evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached body sys Yfc before ->Ya before(strlit "out")packet ->
reached body sys Yax after2 ->evaluate(Yax,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->
reached body sys Yfc before2 ->Ya before2(strlit "out")packet2 ->
memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 ->
(forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(YMV sys after2 after Code
(Yn _ _ _ _ _ _ A2(Yqm after2))(Yn _ _ _ _ _ _ A(Yqm after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(YF3 sys before2 before Code B2 B);subst before2.
unfold Ya in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End Qbq5.

Module QOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

 
Definition Yh5a {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall p k,YdG msg item p k ->
(forall b len,Yvi s sources b len ->YU b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b len,YZ ix b len ->YU b len p k) /\
Y7 s bs tx msg fence first(YdG msg item) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Ylu X s dir packet h ps rs zs/\
forall p k,YdG msg item p k ->Ycw ps rs zs p k).

Lemma Yh5b {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yg3 s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
((exists p k,YdG msg item p k) ->
Yh5a s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->
Yh38 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(Yh3E s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End QOv.

Module Qbq6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpf Qw7 QbR Qxb QU QQ QJ QGO QaR QN Qaq Qas QG Qb69 Qkj Qaxk Qad Qa5 Qae QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh5c {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhF true)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->
aligned 3 buf ->Ya s(strlit "kb")buf ->
Yg3 s ws bs pl msg X item ->YbU s hp ws item ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
Yau ix=60 ->YaB s hp ix ->
(forall b len,YZ ix b len ->w2n bs<=w2n b/\ YU buf 64 b len) ->
Yav(YZ ix)item ->
evaluate(YhF true,s)=(Some(panSem.Return ret),t) ->
Yg3 t ws bs pl msg X item/\ (forall top,Yo t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdG msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(Yha s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YU b n buf 64).
{ intros b n[(-> & ->)|(_&A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:YDR s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YDt _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeO2 hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeO7 initial(YhF true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yo in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:Yg3 s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh3B s t ws bs pl msg Z item L D Byte Keep Early Dz)
as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End Qbq6.

Module Qbq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QboR Qboe Qpf Qw7 Qaq Qad Qaxr Qae QcL.
Open Scope N_scope.

Lemma Yh5d {F}(s t:state 64 F)ws bs pl msg X item h top:
88<=w2n pl ->w2n ws+40<=w2n bs ->
Yo s h ->Yo t top ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yg3 s ws bs pl msg X item ->YbU s h ws item ->
scan_words s t bs msg item ->
Yg3 t ws bs pl msg X item/\YbU t top ws item.
Proof.
intros L End Ptr Now G Data Cache(Dom&Byte&Early&Words&Grow).
pose proof Data as(PW&_&_&_&_&_&Loc&High).
split.
- refine(Ywx t ws bs pl msg(YdG msg item)X item _(fun b len J _=>High b len J)).
refine(Yh3B s t ws bs pl msg _ item L Dom Byte _ Early
(Ywx s ws bs pl msg X(YdG msg item)item Data(fun b len J _=>J))).
intros b len a(J&A);exact(Words b len a J A).
- refine(YeOU s t h top ws item Cache(Grow h top Ptr Now)Dom Byte G _).
intros b len a[(-> & ->)|J]C.
+unfold YB in C;apply Early;lia.
+destruct(Loc b len J)as[(P&E)|A].
*unfold YB in C;apply Early;lia.
*exact(Words b len a J A C).
Qed.
End Qbq7.

Module Qbq8.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboU QbR Qxb Qar Qcv QT Qah Qau QbG Qan Qaj QfQ QQ QcB Qab Qai Q2b Qao QJ Qac Qcq Qaa Qaq Qas QG Qaqe Qb9B Qarp Qad Qae.
Open Scope N_scope.

Import QbNN Qcd Qaxi QbnQ Qpf Qw7 QbSv Q95 Qa5 QbNV QcL.

Theorem Yh5e input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s hp st ->(forall b len,YZ st b len ->w2n bs<=w2n b) ->
Ya9 start ws ->YbU s hp ws item ->
Yg3 s ws bs pl msg X item ->Yav(YZ st)item ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) /\
YaB t top st/\Yav(YZ st)next/\
YbU t top ws next/\Yg3 t ws bs pl msg(YgN s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready
(PW&Placed&_&_&_&_&Loc&High)Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Yh0x input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)
as(Pt&h&next&Hp&New&Locations&Carry&Updated).
unfold Yo in Hp;rewrite P in Hp;injection Hp as<-.
destruct Live as(BaseSt&W&Wide&Live).
pose proof(Yha s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Yco,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(YFR input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L&E).
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower(YZ st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_&Slot&Width&Older&R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End Qbq8.

Module Qbq9.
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
Import Qpf Qboe Qbq6 Qbq7 Qbq8 QboQ QboT QboR QeG QT Qah Q95 QU Qau Qan Qaj Qbnl QlK QQ Qab Qai Q2b QJ QaV Qcd Qac Qaa QN Qaq Qas QG Qm1 Qaxr Qaxk Qad Qd0 QcL.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yh5f input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
aligned 3 buf ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
Ya en(strlit "addr")addr ->Yni en tx addr ->
Yh2c en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
Yg3 en ws bs pl msg X item ->Yo en hp ->YbU en hp ws item ->
w2n ws+40<=w2n bs ->Ya9 start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next,Yg3 t ws bs pl msg(YgN en t X)next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yae _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
refine(Yh3J en t ws bs pl msg X item addr buf rv Me L ltac:(lia)BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs msg item ->
Yg3 z ws bs pl msg X item/\YbU z h ws item).
{ intros p z h Site H Words.
refine(Yh5d en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh2m en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)
as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];
destruct R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);
assert(Floor:forall b len,YZ st b len ->w2n bs<=w2n b/\YU buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh5c start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
exists item;exact(Ywx last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yh5e input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim
ltac:(now rewrite Eq)ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live h H) (fun b len J=>proj1(Floor b len J))
Work CacheB DataB Gap Mark ltac:(lia))as(top&next&P&Al' &Grow&Name' &Live' &Gap' &WC&DM).
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh5c start u last top buf rv bs msg st ws pl(YgN before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)
Align LocalK(YOL mid u ws bs pl msg _ next L Exit DM)(YwB mid u top ws next Exit WC)
Name' Size(Qaxk.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
exists next;refine(Ywx last ws bs pl msg _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite<-E;exact Q.
Qed.
End Qbq9.

Module QbqA.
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
Import QaA Qpf Qbq9 QboH Q8n QHB QboZ Qboa QeG Qar QA0 QT Q95 QU QbG Qan Qbo9 Qy4 Qbnl Qa8 Qai QJ Qb9 QN QG Qvo Qy6 QtW Qcj Qd0 QcL.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Lemma Yh5g {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yg3 en ws bs pl msg X item ->
Yh38 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
Yh2O en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Live) &_) (w&r&Geometry).
assert(Ready:exists top,YbU en top w r).
{ destruct Geometry as[(_&W)|( (top&_&W) &_)];[exists bs|exists top];exact W. }
destruct Ready as(top&N& (_&SlotR) &_&_&R).
rewrite Name in N;injection N as<-.
assert(item=r).
{ apply(Ya7 en h top item r(YaQ _ _ _ Live)(YaQ _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End QbqA.

Module QT4.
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
Import lemmas.
Import Parameters.
Import alignment.
Import QaA QbR Qes QY Qb35 Qbb Qb9 Qbz QeH QRc QV4 Qbj QaI QaxV QaR QO3 Qaq Qas Qbo7 Qy6 QbnS Qbnd QaQ Qad Qcj QIP.
Open Scope N_scope.
Import QHB Qy4 Qvo Qkj Qjz Qac QZ Qd5 QM9 QmF QYQ.
Lemma Yh5h {F}(s t:state 64 F)msg:
Yl t=Yl s ->Yms s msg ->Yms t msg.
Proof.
intros E H hp ix P N R.
change(Yo(Yl t)hp)in P;change(YaB(Yl t)hp ix)in R.
change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A&M&W).
split;[change(Yh2z(Yl t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(YaR(Yl t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(YCO t s hp q(eq_sym E)Q)).
Qed.

Lemma Yh5i {F}(s:state 64 F)msg dir buf:
YMu s dir buf ->w2n buf<=w2n msg ->Ybz s msg ->Yms s msg.
Proof.
intros Span B(M&K)hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(YH8 s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(YH8 s msg ws Bind M K q J);pose proof(Yre s hp q b n Q I);lia.
Qed.

Lemma Yh5j {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->
forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec).
Proof.
intros Fit W spec[<-|[<-|[]]];unfold Yj;apply W;unfold YB;cbn[record_offset];rewrite Yq by lia;lia.
Qed.

Lemma Yh5k {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yb8 X u v ->
YkA u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydm u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->
Yms u msg ->Yms v msg.
Proof.
intros Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Eix:ix=st).
{ apply(YFJ u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M&W) &_&Whole).
destruct(Yzg u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
assert(WordEq:forall a,YB msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b&n&Xb&D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(Yf0M u v msg _ _ _ Warm Bind
(Yh5j u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(Yf0M u v msg _ _ _ Warm Bind
(Yh5j u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(YFJ u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _(Yx r)(ex_intro _ 88
(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z&k&Jz&D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End QT4.

Module QbqB.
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
Import Qbk0 QDo Qbk1 QbXI Qblj Qar QT Qd3 QaJ QZ Qap QaF QaC QQ Qbm Qab Qcg Qao QJ QaV Qac QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Definition Yh5l main(start:state 64 F)lower ws:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yq2 x z ws bs.

Theorem Yh5m main(start t:state 64 F)lower ev rec ws:
mapped start ->Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->
Ygtr s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->
Yh5l main start lower ws ->
evaluate(YA,s)=(None,t) ->Yq2 s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:YeC ev rec q).
{ pose proof Fe as(Base&End&_).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia);
[cbn in I|];lia. }
refine(proj2(YgQt 255(or_intror(or_introl eq_refl))main start s t ev rec q
Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x/\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(YgRR h y ev P r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Move(Old&Q);split.
+exact(Y7t s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia))Q).
- intros site f args x p ls rt v z Name At Here(Old&Q)En Eval Bound;split.
+exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End QbqB.

Module QbqC.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcM Qo3 Qbk0 QbkW QbT1 QhF Qb7z QfJ Q6d Qhl Q8t Qx2 Qar QT Qan QaJ QaF QwN QaC Qpd QQ QaL Qai QJ Qaa QN QG QbSx Qbm9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yh5n {F}(s t:state 64 F)bs:=
forall ws item,YaC s ws item ->Ycd s ws bs ->Ycd t ws bs.

Theorem Yh5o input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yh5n s t bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders(Loc&Marks&_)Good Keep Layout.

destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(Yguo s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call)as Step.
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(ws&item&items&Placed&Gap0&Common&Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows&PostCache).
destruct Layout as(w&row&_&Work&PW&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj(Keep ws item(proj1 Prefix)Placed)
(conj Position(conj PostCache(conj(proj1 Gap0)PostRows)))))).
Qed.
End QbqC.

Module QbqD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qbk2 QbqB Qbk0 QbkV QbkS Qbk3 QbkL QbqC Qbk4 Qb7z QfJ Q6d Qw3 Qef Qx2 Qtz Qar QY QT Qfb Qan QaJ Qaj QaC QQ Qa8 QbP Qab Qai QJ Qcd QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yh5p input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yru msg tx s ->Yga s tx ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->
eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 start ws ->
Yh5l s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->
Yh5n s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w&row&_&Work&_&_&_&Prefix&_).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws/\w2n ws+40<=w2n bs).
{ destruct Live as(hp&_&_&_&Base&_& (_&Sl) &_&A&_).
destruct Placed as(u&v&_&tab&_&_&_&_&SlotWs&Bound&_).
unfold Yj in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_&_&_&h&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(Yh5m s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws
M(proj1 St)Site Fetch Fr Gap(YcD s ev rec St)Roof Time _(Band ws(proj1 Bounds)(proj2 Bounds)Work)Run q ltac:(lia)Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7d start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygtw s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygtu input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygtv input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Yguc input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguk input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygun input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbqD.

Module QbqE.
Import asm.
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
Import QjA Qbk0 QbXh Qblj Qar QY QT QU QcA QZ QaC QQ QbP Qab Qbn Qao QJ Qb9 Qmc QN Qaq Qas Qa2 QbmE Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynb o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma Yh5q ws(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yq2 x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya7 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yav(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(Ygye y z ev hp a _ v(n2w 88)(w2n bs+80-88)Mx Act
(conj(Ycf y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(Yfg _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End QbqE.

Module QbqF.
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
Import QEh QjA Qbk0 QB2 QOL QOk Qef Qb6 Qblj Qx2 QbmZ Qiz QgZ QeE Qar QT Qah QU Qau Qan QaJ QaT Qaj Qa9 Qm5 QaC QxE Qca Qbk QQ Qa8 Qab Qai Qc8 Qaf Qao Qs5 QJ Qcd Qac Qag Qaa QN QdF Qa2 QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5r ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 start ws ->Yq2 en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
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
exact(proj2(proj2(YgzL ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0))).
Qed.

Theorem Yh5s ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 boot ws ->Yq2 x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh5r ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgK x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
Low Top Work).
Qed.
End QbqF.

Module QbqG.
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
Import QjA Qbk0 QDo QbYI QbkN QbWT QbXZ Q6d QbhQ Qef Qblj Qx2 Qiz Qar QY QT Qah Qce Qan QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai Qao QJ Qac Qaa QN QdF Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5t ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yq2 x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.

destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)
as(w&item&L0&Placed&Gap0&Seed&Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_&_&_&_&hp&old&fresh&warm& (H&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q Low Top.
refine(YYS input ctxt initial k y z ev hp v q D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex H Max ltac:(lia)_ Call).
refine(Ygue s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good)ev Ev l data cap Slot Data Size Small Heap)as(Above&_);left;lia.
Qed.
End QbqG.

Module QbqH.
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
Import QjA QbXP QbYM QbYJ Qbjy Qbk0 QDo QbYI QbkM QbXZ Qb7z Q6d QbhU QbhQ QbhS Qef Qb6 QbhY Qblj Qx2 Qtz Qiz QdZ Qar Qcv QY QT Qah QDa Qce Qan QaJ Qap QfN QaF Qaj QaC QAA QQ Qih Qa8 QbP Qab Qai Qbn Qao QJ Qac QeN Qaa QmS QN QdF Qa2 QG Qc0 QhR Qad Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5u {F} ws(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>Ynb s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YF s ev ->Yb6 s x bs tx msg fence first ->Q x ->
mapped h ->YF h ev ->YH ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yct s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,YxS s tab ev a ->memory x a=memory s a) ->
Ygd x ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yq2 x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)
Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YZ7 _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfB _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdZ.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygk 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycf x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFU s x y tx msg Step(YMc x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)
as(w&item&L0&Placed&Gap0&Seed&Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_&_&_&_&ptr&old&fresh&warm& (Now&_&_&BT&TF&FM&MF&FH&_) &_).
intros a Low Top.
refine(Ygtn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
-
intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.

Theorem Yh5v ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yru msg tx s ->Yga s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yq2 x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb6 s x bs tx msg fence first).
{ refine(YgTw h x site args(fun u=>Yb6 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(YiS u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygud input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJv input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.

exact(Ygpk input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeL s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(YgpY input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh5u ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QbqH.

Module QbqI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qbk2 QbqB Qbk0 QbkV QbkS Qbk3 QbkL QbqC Qbk4 Qb7z QfJ Q6d Qw3 Qef Qx2 Qtz Qar QY QT Qfb Qan QaJ Qaj QaC QQ Qa8 QbP Qab Qai QJ Qcd QN QG QbqD QbqE QbmO QbqF QbqG QbqH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yh5w input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yru msg tx s ->Yga s tx ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->
eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
Yh5n s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(Yh5p s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7d start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Yh5q s bs pl rows n bo arr tx log buf msg fence first Before After ws
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(Ygz3 ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(Ygz1 ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(Yh5s ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(Yh5t ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yh5v ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbqI.

Module QbqJ.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YX1(bs tx msg base:word 64)off:Prop:=
(base=bs/\off=72) \/ (base=tx/\ (off=8 \/off=40)) \/
(base=msg/\ (off=152 \/off=160)).

Definition Yh5x {F}(s t:state 64 F)bs tx msg:Prop:=
forall base off,YX1 bs tx msg base off ->
Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.

Lemma Yh5y {F}(s u t:state 64 F)bs tx msg:
Yh5x s u bs tx msg ->Yh5x u t bs tx msg ->Yh5x s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E&H);destruct(B b i P)as(D&G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.

Lemma Yh5z {F}(s t:state 64 F)bs tx msg:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yh5x s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold Yj;now rewrite E|].
intros h r _;exact(YhG s t h r E D B).
Qed.

Lemma Yh60 {F}(s t:state 64 F)bs tx msg:
Yl t=Yl s ->Yh5x s t bs tx msg.
Proof.
intro E;apply Yh5z;[exact(f_equal(@memory _ _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)].
Qed.

Lemma Yh61 {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->
List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->
YX1 bs tx msg base off ->Yj s base off=Word(Yx r) ->YaP s h r ->
List.In r old \/ (List.In r fresh/\exists spec,List.In spec tx_rows/\record_offset spec=off/\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,
List.Forall2(YaR s base)specs items ->List.In spec specs ->record_offset spec=off ->
(forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(Ybl _ _ _ _ spec Bind Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 G q(Inc q I)))Same). }
destruct P as[(-> & ->)|[(-> &D)|(-> &D)]].
- left;apply(Find _ _ YaF B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec&I&E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->];
[apply(Find _ _(Build_record_table 152 20 24 4)W)|apply(Find _ _(Build_record_table 160 52 56 4)W)];
[cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End QbqJ.

Module QbqK.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO Qb9 Qkk Qoh QaI Qaq Qas Qb8w QaQ Qbt QaW QbqJ QgG Qbc Qaz Qbb Qbd Qcp QeP Qeo QbXc QOu Qar Qe2 Qap Qbq QQ QeF Qcg Qac Qbj QN QEo Qad Qb8n QbMa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first).
Definition Yh62(s t:state 64 F):=RM t/\Yh5x s t bs tx msg.
Lemma Yh63(s t:state 64 F):RM s ->Yl t=Yl s ->Yh62 s t.
Proof. intros R E;exact(conj(proj1(YfxU bs pl rows n bo arr tx log builder msg fence first s t R E))(Yh60 s t bs tx msg E)). Qed.
Lemma Yh64(s u t:state 64 F):Yh62 s u ->Yh62 u t ->Yh62 s t.
Proof. intros(_&A)(B&C);exact(conj B(Yh5y s u t bs tx msg A C)). Qed.

Lemma Yh65(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yh62 s t.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)R
H D B Keep;split;[exact R|intros base off P].
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yj;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yep s t h r Tr D B).
pose proof(Yh61 s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).

pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold YB in Cell;apply Keep;lia.
Qed.
End Steps.

Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@Yh62 F bs pl rows n bo arr tx log builder msg fence first).

Lemma Yh66(o s t:state 64 F):
Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Yh64 bs pl rows n bo arr tx log builder msg fence first o s t A
(Yh63 bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.

Lemma Yh67(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H
ltac:(unfold Yo;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max)
(K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Yh64 bs pl rows n bo arr tx log builder msg fence first o s t A
(Yh65 bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma Yh68(o s t:state 64 F):Yle s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(Yh67 o s t A D B _ W);intros;now rewrite G.
Qed.

End Steps.
End QbqK.

Module QbqL.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP QbqJ QbqK Qfv QaH Qbz Qb8R Qly.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Lemma Yh69 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yh5x s t bs tx msg ->memaddrs t=memaddrs s ->
YJR s bs tx msg ->YJR t bs tx msg.
Proof.
intros(h0&_&_&_&H0&_)R P Dom
((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).

assert(Move:forall base off h r,YX1 bs tx msg base off ->
Yj s base off=Word(Yx r) ->YaP s h r ->
Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh61 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,YX1 bs tx msg msg off ->YjK s msg off ->YjK t msg off).
{ intros off K L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YX1;auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(unfold YX1;auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+destruct(Move bs 72 hb b ltac:(unfold YX1;auto 6) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold YX1;auto 6|exact Aa].
- apply Link;[unfold YX1;auto 6|exact Ak].
Qed.
End QbqL.

Module QbqM.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP QbqJ QbqK Qfv QaH Qbz Qb8R Qly QbqL Qb8T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition Yog {F}(origin x:state 64 F)bs tx msg:Prop:=
YJR x bs tx msg/\
forall off,off=152 \/off=160 ->Yj x msg off=Yj origin msg off.

Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:
Yl y=Yl x ->Yog origin x bs tx msg ->Yog origin y bs tx msg.
Proof.
intros E(R&K);split;[exact(Yf3M x y bs tx msg E R)|].
intros off I;change(Yj(Yl y)msg off=Yj origin msg off);rewrite E;exact(K off I).
Qed.

Lemma Y5K {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yh5x s t bs tx msg ->memaddrs t=memaddrs s ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros A B P D(R&K);split;[exact(QbqL.Yh69 s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End QbqM.

Module QbqN.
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
Import QaA Qb6 Qbgt QT Qah QU QRn QeZ Qce QaJ QbF Qap QaF QaU QQ Qbm QaE Qcg QJ Qgr Qac Qoy Qiu QaI QmS QN QGL QbEt Qat Qgy QbqM QbqK.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.


Lemma Yh6A {F} (op:N) (Kind:List.In op Yfax)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
Ya3 a ev rec ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=fun y=>(Yam y bs pl rows n bo arr tx log builder msg fence first/\Yog a y bs tx msg) /\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in
(forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl a ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->
(Yam y bs pl rows n bo arr tx log builder msg fence first/\Yog a y bs tx msg)) ->
evaluate(YA,a)=(None,out) ->Yog a out bs tx msg/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ exact(conj(Ycl x y bs pl rows n bo arr tx log builder msg fence first SF(proj1 I))
(pinned_frame a x y bs tx msg SF(proj2 I))). }
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl a ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(YuA op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(YuA op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- destruct(Yh67 bs pl rows n bo arr tx log builder msg fence first z z u
(Yh63 bs pl rows n bo arr tx log builder msg fence first z z(proj1 Qz)eq_refl)D B
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)ltac:(intros p H0;apply Words;lia))as(Ru&Peers).
exact(conj Ru(Y5K a z u bs pl rows n bo arr tx log builder msg fence first(proj1 Qz)Ru Peers D(proj2 Qz))).
- destruct(YnI entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
Qed.
End QbqN.

Module QbqO.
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
Import QbMc Qbk0 QDo Qbk1 QvS Qqp QbR Qar QT Qah QU QRn QeZ Qf4 Qce QaJ QbF Qap QaF QaC QaU QQ Qbm Qab QaE Qcg Qao QJ QaV Qac Qoy Qiu QN QGL QbEt Qa2 Qat Qb8R QbqM QbqK QbqN QaI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Context(head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(F:=F)).
Local Abbreviation Both:=(fun x=>Inv x/\Step x).

Definition Yh6B main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->Both x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z/\YqM x z bs tx msg.

Theorem Yh6C main(start t:state 64 F)lower ev rec:
mapped start ->Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Yh6B main start lower ->
(forall x,Step x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->
Inv s ->evaluate(YA,s)=(None,t) ->Inv t/\YqM s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->Both y/\YqM s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRR h y ev(fun u=>Both u/\YqM s u bs tx msg)r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z Mx Move((Gx&Old) &Re);split.
2:{ refine(YzC s x z bs tx msg Re _).
pose proof(Yh68 bs pl rows n bo arr tx log builder msg fence first x x z Move
(Yh63 bs pl rows n bo arr tx log builder msg fence first x x(Tables x Old)eq_refl))as(Rz&Peers).
intros Rx;exact(Y5K x x z bs pl rows n bo arr tx log builder msg fence first
(Tables x Old)Rz Peers(proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+exact(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+exact(Y7t s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here(Px&Re)En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz&Ext).
exact(conj Pz(YzC s x z bs tx msg Re Ext)).
- split;[|exact(YyQ s h bs tx msg Eq)].
split;[exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfax)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(Yh6A op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first
Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_&Old) &Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=Ya0 s(n2w op)).
pose proof(YiO main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl s ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(YuA op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(YuA op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(Yu4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yag true)allow _(Ymy,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End Layout.
End QbqO.

Module QbqP.
Import asm.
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
Import QmG QaB QjA QvS Qqp QbN2 QbHK Qar QY QT QU QDr QcA QZ Qap QaF QQ QbP Qbn Qac Qbz Qbo Qmc QN Qas Qc0 QhR Qad Qcp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Lemma Yh6D {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(YfyL head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152)
(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma Yh6E {F}(head s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(Yh6D head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168(YhG s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before Low O After(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.

Lemma Yh6F {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N&Ix&LF&LH)Addr C E Before Low O After Init.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(Yh6E head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before Low O After(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End QbqP.

Module QbqQ.
Import asm.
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
Import QjA QbXh QvS Qqp QbqP Qar QY QT QU QcA QZ QaC QQ QbP Qab Qao QJ Qmc QN Qas Qa2 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma Yh6G(head h x z:state 64 F)cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n log<=floor ->w2n log<=w2n arr+128 ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(Yh6D head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before Low Ord ltac:(lia)
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End QbqQ.

Module QbqR.
Import QcB QdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QjA Qhh Qbk0 Qbk1 QbhH Qbic Q6d QHK QvS Qef Qb6 Qbik Qqp Qx2 Qiz Qar QT QU Qan QaF Qaj QaC QgL QQ Qa8 Qab Qai Qao QJ Qac Qaa QN Qa2 QG Qd0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yh6H input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynb o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->
Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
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
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(Y6Z o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows&Cache).
destruct Key as[Sep|New].
- assert(Mode:Yd5 y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(YoN y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(YfZ y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
exact(Ygrc input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(Yk3 y bs tx msg fence first key
(Yb9 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
refine(proj1(Ygrm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QbqR.

Module QbqS.
Import QcB QdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qbg QjA Qjg QbMc Qbk0 Qbk1 QbXh QhF Q6d QbTg QvS Qqp Qx2 Qiz Qar QT QU Qan QrP QZ QaF Qaj QaC QgL QQ QbP Qab Qai Qao QJ QaV Qac Qaa QN Qa2 QG Qd0 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yh6I input ctxt s0 k sys head cell dir floor packet stop(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>Ynb o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
(exists ws item items,Ycd o ws bs/\Ygtq o bs pl bo tx log msg fence items item/\
Ybw o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\
YbF o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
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
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
intros(ws&item&items&Placed&Gap&Seed&Prefix)PL O BA Low SP Nib OriginHead Init.
assert(Mid:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item items Placed Gap Seed Prefix)as(Rows&Cache).
exact(proj1(YgJh input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first(n2w 0)address lo items target _
D M0 Sys At U P(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)
Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem Yh6J input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynb o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->
Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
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
exact(Yh6I input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run
(Y6Z o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))
PL O BA Low SP Nib OriginHead(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End QbqS.

Module QbqT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaQ Qad QaH Qaq QZ QY Qbiy Qqp Qd5.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qaq.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qaz Qas Qbt Qcp QaA.

Import Qr2 QjI Qb9 QeP Qbd Qbb QeI Qd5 Qaq Qly Qb8R Qbj QaI Qcj QaxV.
Lemma Yh6K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YqM s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(Ygs8 s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a[I|[I|[I|(r&b&len&In&Peer&Seg&C)]]];apply K;
[now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_&_&_&_&_&_&Fit&Top&_).
pose proof(w2n_lt hp).
intros i I;unfold Yj;apply K;right;right;left;unfold YB.
destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbqT.

Module QbqU.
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
Import Qir QcM Qbk0 QbkO QbXM QbWR QbkP QbkQ QbkN QbS7 Q6d Qbgt Qx2 Qar QY QT Qah Qa3 Qap QfN QaF QaC Qd5 QQ Qab QJ QmS QN Qaq QG Qad QZ QvS Qb8H QbWT QbR QmF Qee Qvw QbqT Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Theorem Yh6L input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH ev ->YF s ev ->YF x ev ->Yct s ev rec ->
Yj s ev 88=panSem.Word l ->YgR3 s x ev ->
w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YZF s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqM x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO(Pair& (Warm&Fields) &Early).
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOV x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7z bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Yguh input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(YYS input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia)_ Run).
refine(Ygue s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet)ev E l data cap Slot Data Size SmallCap Heap)as(Above&_);left;lia. }
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh6K x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf2u x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbG _ _(Ybx(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros[].
*exact(YbG _ _(Ybx(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbG _ _(Ybx(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrj x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhD x t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End QbqU.

Module QbqV.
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
Import QjA Qbk0 QDo Qbk1 QbYI QbkM QbqU QvS QbXZ Q6d QbhQ Qef Qb6 Qx2 Qiz Qar QY QT Qah Qce Qan QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai Qao QJ Qac Qaa QN QdF Qa2 QG QbqT Qqp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh6M input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqM x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.

pose proof(Ygud input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCw h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(YzC x y z bs tx msg(YyQ x y bs tx msg eq_refl)(proj2 result)))
(Yh6L input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call PL BO(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QbqV.

Module QbqW.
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
Import QcM Qbk0 QbkQ QfJ QbS7 Q6d QHg Qx2 QEl Qar QnZ QaF QaC QkU Qd5 QeN QaI QmS QaR QN Qaq Qad QY QZ QvS Qb8H QbR QmF Qee Qvw QQ QbqT Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

 
Theorem Yh6N {F} head cell dir floor packet stop(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop)cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YF s ev ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcI s ev base len/\w2n msg+176<=w2n base/\
exists owns,Y7 x bs tx msg fence first owns/\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqM x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO(Pair& (Warm&Fields) &Early).
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y7z bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ys0 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIY x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybe x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y0U x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y0U x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y0U x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_&Above&_);left;lia]. }
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh6K x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf2u x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrj x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhD x t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End QbqW.

Module QbqX.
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
Import QbXP QbYM Qbjy Qbk0 QDo Qbk1 Q6d QbqW QvS Qb6 Qx2 QdZ Qcv QY QT Qa3 QDa Qce Qap QfN QaF QaC QAA QQ Qih Qab Qbn Qao QJ QeN Qkm QN Qib Qa2 Qc0 QhR Qad Qam QbqT Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh6O {F} head cell dir floor packet stop(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>Ynb s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YF s ev ->Yb6 s x bs tx msg fence first ->Q x ->
mapped h ->YF h ev ->YH ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yct s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,YxS s tab ev a ->memory x a=memory s a) ->
Ygd x ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqM x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)
Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YZ7 _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfB _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdZ.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygk 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycf x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFU s x y tx msg Step(YMc x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(YGk(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYn y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine((fun result=>conj(proj1 result)(YzC x y t bs tx msg(YyQ x y bs tx msg eq_refl)(proj2 result)))
(Yh6N head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(Yev s ev)cursor top
Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al(conj More Cap)D Byte _ _ _ My PL BO(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "bal_accounts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "bal_idx_stor")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "bal_idx_accts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya1 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygtn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QbqX.

Module QbqY.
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
Import QjA QbqX QvS QbYJ Qbk0 QDo QbYI QbkM QbXZ Qb7z Q6d QbhU QbhQ QbhS Qef Qb6 QbhY Qx2 Qtz Qiz Qar QY QT Qah Qce Qan QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai Qao QJ Qac Qaa QmS QN QdF Qa2 QG QbqT Qqp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh6P input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yru msg tx s ->Yga s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqM x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb6 s x bs tx msg fence first).
{ refine(YgTw h x site args(fun u=>Yb6 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(YiS u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygud input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJv input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.

exact(Ygpk input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeL s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(YgpY input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh6O head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call PL BO Gx).
Qed.
End QbqY.

Module QbqZ.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW QbqJ Qcp QeP Qbd Qbb Qac Qno Qgr QaH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.






Lemma Yh6Q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall base off, (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)) ->
Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h&os&fs&ws&_&_&_&_&_&_&_&_&BG&_&Bl&_).
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ os YaF Bl Mem)as(pre0&item0&post0&_& (Slot&_)).
destruct(YoQ s t bs _ ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(Ycl s en bs pl rows n bo arr tx log builder msg fence first Entry R)
as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&Bs&Ts&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl en bs _ old YaF Block Mem)as(pre&item&post&Eo& ((_&Cell) &_)).
unfold Yj in Cell;rewrite(f_equal(@memory _ _)Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold Yj in Field;rewrite Field in Cell;injection Cell as Id.
unfold Ya in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready&Away).
pose proof(Ykj en fin hp item key(n2w 1)rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len a L Size End(proj1(Yfg _ _)Away b len Own)C). }
split.
- unfold Yj;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yep s t floor r Tr D B).
assert(Bind:Yj en base off=Word(Yx r)).
{ unfold Yj;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
 
assert(Side:exists spec items,
(items=fresh \/items=warm) /\record_offset spec=off/\
exists specs,List.In spec specs/\List.Forall2(YaR en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp&items&Which&Off&specs&Member&Rows).
destruct(Ybl _ _ _ _ sp Rows Member)as(p&q&rest&E& ((_&Read) &_)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(Ya7 en floor hp r q(proj1(Yh3 s en _ _ Entry Tr)) (proj1(proj1 Group q Iq))Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:Yx item<>Yx r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh++warm))(Yx item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L&_&St&Rep).
destruct(YcA en hp _ _ _ _ Rep L St b len Seg)as(Low&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len x Low Size End(proj1(Yfg _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End QbqZ.

Module Qbqa.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW QbqJ Qcp QeP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.





 
Lemma Yh6R {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
forall base off,YX1 bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->
Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
Sp Field M T Body.
destruct(Ybl _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YU b len c k) ->
YB b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yav(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ykj s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(Yfg _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YvG s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YB,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }

intros base off P Apart;split.
- unfold Yj;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Owned bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yep s t h r Tr D B).
pose proof(Yh61 s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:Yx item<>Yx r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx rest0)(Yx item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q&_)|[(_&A)|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx(rest0++warm))(Yx item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma Yh6S {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Yh5x s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(Yh6R s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros[->| ->];assumption.
Qed.

Lemma Yh6T {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp=64 ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Yh5x s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(Yh6S s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia)ltac:(lia)).
Qed.
End Qbqa.

Module Qbqb.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP QbqJ QbqK Qfv QaH Qbz Qb8R Qly QbqZ Qbgq QbgZ QbqM Qbqa Qeb QM8 QO4 QnT Qgr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma Yh6U {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->
Yog origin s bs tx msg ->
(RM t/\Yog origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run(Reads&Pins).
assert(Post:RM t/\YZo t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(Ydbn s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(YdcP phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
pose proof R0 as(h0&os&fs&ws&H0&_&_&_&_&_&_&_&_&TG&_&Tx0&_).
destruct(Ybl s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)TG Slot K Run)
as(en&fin&rv&Tab&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 8=Word(Yx item)).
{ change(Yj(Yl en)tx 8=Word(Yx item));rewrite Entry;exact(proj2 Slot). }
pose proof(Yh6R en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)_ rv
(Ycl s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)
Cell Me Tab(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,YX1 bs tx msg base off ->off<>8 ->
Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r).
{ intros base off Kind N.
destruct(Yh60 s en bs tx msg Entry base off Kind)as(E&A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B&C).
destruct(Yh60 fin t bs tx msg Exit base off Kind)as(D&F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct Reads as
((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).

assert(Move:forall base off h r,YX1 bs tx msg base off ->off<>8 ->
Yj s base off=Word(Yx r) ->YaP s h r ->
Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E&Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite<-E in Sl.
pose proof(Yh61 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjK s msg off ->YjK t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Sl&Tr);exists r;exact(Move msg off h0 r(or_intror(or_intror(conj eq_refl Km)))ltac:(destruct Km;lia)Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YX1;auto 7)ltac:(lia) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+exact PostIndex.
+destruct(Move bs 72 hb b ltac:(unfold YX1;auto 6)ltac:(lia) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End Qbqb.

Module Qbqc.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP QbqJ QbqK Qfv QaH Qbz Qb8R Qly QbqZ Qbgq QbgZ QbqM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma Yh6V {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Ygw s bs addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros R0 R Ready M K Run(Reads&Pins).
pose proof(Yh6Q s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(YgoL s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
pose proof R0 as(h0&_&_&_&H0&_).
destruct Reads as
((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).

assert(Move:forall base off h r,((base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160))) ->
Yj s base off=Word(Yx r) ->YaP s h r ->
Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh61 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group(or_intror Kind)Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjK s msg off ->YjK t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r(or_intror(conj eq_refl Km))Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qbqc.

Module Qbqd.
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
Import Qeb QaB QbXm Qcw Qar QUm Qg6 QMe QiL Qac Qjl QbV4 QbXl Qtz Qee QT QU Qan QrP Qaj QaC QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa Qbj QaI QMy QN QG Qbqb Qbqc QbqM QbqK QbMY Qb9 QbgZ Qgr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>Yog origin x bs tx msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.

Lemma Yh6W(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:Ygw mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp&_&_&_&H&Al&_).
destruct(YfxP mark bs key hp H Al(Yif s mark bs key Entry Phase))
as(tab&Slot&h&r&Ph&Addr0&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya7 mark h h0 r r0(proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(Yh6V origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read(pinned_frame origin marked before bs tx msg Next Pz))as(_&End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.

Lemma Yh6X(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yh6U origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(pinned_frame origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yh6U origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(pinned_frame origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yh6W marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem Yh6Y origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yh6X bs pl rows n bo arr tx log builder msg fence first origin
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y5K origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(Yh65 bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbqd.

Module Qbqe.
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
Import Qbg Qbqd QbqM QbqJ QbYZ QCe QT QU Qan Qaj QQ QbT QsN QnT Q47 Qab Qai QJ Qaa QXy QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Theorem Yh6Z origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yog origin en bs tx msg ->Yog origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YrJ en y bs tx msg fence first).
{ refine(Yp2 en x y bs tx msg fence first(YvF en x _ _ _ _ _ eq_refl)_).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgUO input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(Yif en x bs key eq_refl Kb)eq_refl
(YQ2 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh6Y origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(Yif en x bs key eq_refl Kb)eq_refl
(YQ2 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)
(pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with|- Yog _ ?fin _ _ _=>
exact(Y5K origin y fin bs pl rows n bo arr tx log builder msg fence first Ry
(YQ2 y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte)
(Yh5z y fin bs tx msg(f_equal fst Data)Dom Byte)Dom Py)end.
Qed.
End Qbqe.

Module Qbqf.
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
Import QaA QIF QY QT QU QFX QZ QaC QgO QQ Qb9 Qkk Qoh Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW Qbb Qac Qbd Qcp QeP QbqJ QbqK Qfv QaH Qbz Qb8R Qly Qa5 QajC QQm Ql2 Qd5 QbqM Qb8Z Qbip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yh6a {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->YaP s hp r ->
YX2 hp r key ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Gr&_&Bnd)IrG Tr RQ M T K V Run
(((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak) &Pins).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=(old++fresh)++warm)in*.
destruct(Ygrt s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Rq:forall q,List.In q G ->forall segbase k,YZ q segbase k ->88<=w2n segbase/\24<=k/\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcA s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->Yav(fun segbase k=>segbase=segb/\k=len)r ->YB segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(Ykj s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(Yfg _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->YB segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->Yx q<>Yx r ->YZ q segb len ->YB segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite<-(Pins off I);unfold Yj;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold YB;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,YX1 bs tx msg base off ->
Yj s base off=Word(Yx q) ->YaP s h q ->
exists z,Yj t base off=Word(Yx z) /\YaP t stop z/\
Yx z=Yx q/\Yau z=Yau q).
{ intros base off h q Kind Slot Row.
assert(Cell:Yj t base off=Yj s base off).
{ unfold Yj;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by lia;lia]. }
pose proof(Yh61 s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J&_)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(Yx q=Yx r))as[E|Ne].
- assert(q=r)by exact(Ya7 s h hp q r(proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(YWL t hp stop q);[|exact(proj1 Span)].
apply(Yep s t hp q(conj(proj1(proj1 Gr q Iq))(proj2 Row))Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,YX1 bs tx msg msg off ->YjK s msg off ->YjK t msg off).
{ intros off Kind L top Ptr;unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
destruct(L hp H)as(z&Slot&R);destruct(Move msg off hp z Kind Slot R)as(q&S&P&_);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YX1;auto 6) (proj2 Sc)Rc)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+destruct(Move tx 8 ha a ltac:(unfold YX1;auto 6) (proj2 Sa)Ra)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+destruct(Move bs 72 hb b ltac:(unfold YX1;auto 6) (proj2 Sb)Rb)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold YX1;auto 6|exact Aa].
- apply Link;[unfold YX1;auto 6|exact Ak].
Qed.

Lemma Yh6b {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->YaP s hp r ->
YoP(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcZ(table_arrays_at r))(table_stride r)key(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(Yh6a origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret
Lay Member Tr(or_intror Key)).
Qed.
End Qbqf.

Module Qbqg.
Import asm.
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
Import QaA QjA QCe Qb6 QbXf QbN1 Qar QY QT QU QcA QZ QQ QbP QR1 Qac QiD Qmc QN Qas Qad Qcp Qae.
Import QbqJ QbqM Qbqf QaI FirstDirectRows.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma Yh6c {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b rv:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(YgRv s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Start;exact M).
assert(Pe:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Start;exact Hp).
assert(Slot:Yj entry msg 152=Word(Yx a))by(change(Yj(Yl entry)msg 152=Word(Yx a));rewrite Start;exact S152).
pose proof(YhG s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yau a<=dimword 64)by(now rewrite Bytes).
assert(Rt:Yam entry bs pl rows n bo arr tx log builder msg fence first)
by(exact(YhH s entry _ _ _ _ _ _ _ _ _ _ _ _ RM(f_equal(@memory 64 _)Start)(f_equal(@globals 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start))).
destruct Rt as(h&u&v&w&L).
pose proof L as(H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Gr&_).
unfold Yo in Pe,H;rewrite Pe in H;injection H as<-.
refine(Yh6a origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re
(or_introl(conj Hi Width))Me T K V SetCall(pinned_frame origin s entry bs tx msg Start Pins)).
destruct(Yh61 entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr
(or_intror(or_intror(conj eq_refl(or_introl eq_refl))))Slot Re)as[I|[(I&_)|I]];
apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qbqg.

Module Qbqh.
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
Import Qeb QbXm QbbV QT QU Qan Qaj QOd QQ QbT Qab Qai QJ Qnx Qaa QaI QMy QN Qas QG QaQ Qbt QaW QY Qad QbqJ QbqK Qbqc QbqM Qbqf Qgr Qac Qbj QFX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yh6d origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yog origin s bs tx msg ->Yog origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y77 bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(fun x=>Yog origin x bs tx msg)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&TG&_).
pose proof Kx as(_&item&_&Slot&_).
destruct(Yk9 x y 8 "addr" tx(Yx item)addr(proj1 Mx)TG Slot A Mark)
as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
destruct(Ycl x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&Lay).
destruct(YnC x en tx 8 20 addr Entry Kx)as(h&q&H&Sq&Tr&Wq&Q).
pose proof Lay as(Ptr&_&_&_&_&_&_&_&_&_&Bl&Tx&Wa&Gr&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof(proj2 Sq)as Fld;change(Yj(Yl en)tx 8=Word(Yx q))in Fld.
rewrite Entry in Fld;change(Yj x tx 8=Word(Yx q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(Yh6b origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr(n2w 1)ret0
Lay _ Tr Q _ Tab Key V Body(pinned_frame origin x en bs tx msg Entry I)).
+pose proof(Yh61 en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr
(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq)Tr)as L.
destruct L as[L|[(L&_)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+change(mapped(Yl en));now rewrite Entry.
- intros x y addr v R T Mx(hp&q&H&Sq&Tr&Wq&Q)A Mark I.
refine(Yh6V origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y5K origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(Yh65 bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbqh.

Module Qbqi.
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
Import Qjl Qhh Qbqd QHK QbqK QbqM Qef QbYZ QCe QbhJ Qbqh QT QU Qan QgL QbT Qai QJ Qaa Qbj QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yh6e(origin:S)input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->
w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yog origin s bs tx msg ->Tables t/\Yog origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u/\Yog origin u bs tx msg).
refine(YLL input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I Pins)_ _ _ _ Call).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh63 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(pinned_frame origin u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YH0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(Y5K origin u w bs pl rows n bo arr tx log builder msg fence first Live Post
(proj2(Yh65 bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte
(fun a _=>Keep a)))Dom Read).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache&Ix&_).
destruct Key as[Key|Created].
+assert(Mode:Yd5 en bs tx key).
{ destruct Key as[Low|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix))Low)|now left]. }
destruct(YfZ en bs tx key Ix Mode)as(Tx&Bl).
split.
*exact(proj1(YgUO input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh6Y origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
+destruct(Yk3 en bs tx msg fence first key
(Yb9 s en _ _ _ _ _ _(fun X V=>proj1(YvF s en bs tx msg fence first Fr X V))Created)
Ix)as(Tx&Bl).
split.
*exact(proj1(YgpH input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh6d origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
Qed.
End Qbqi.

Module Qbqj.
Import asm.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import Qjl QjA Qbqe QbXh QB2 QbhH Qbqg Qbqi QbqM Qef Qb6 Qiz Qar QT QU Qan QZ QgL QQ Qa8 QbP Qab Qai Qao QJ Qac Qaa QN Qa2 QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh6f origin(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yog origin x bs tx msg ->Yog origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh6c origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run(pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh6g origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yog origin x bs tx msg ->Yog origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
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
pose proof(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ y bs tx(ev+n2w 240)%w(proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx&Bl).
exact(Yh6Z origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))U P Run Bound Sponge _
Tx Bl eq_refl(proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem Yh6h origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yog origin x bs tx msg ->Yog origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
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
exact(proj2(Yh6e origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v
D(Yn _ _ _ _ _ _ Sys Path)U P(proj1 I)A
(YgK x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)Key)
Sponge Run Bound(pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qbqj.

Module Qbqk.
Import QcB QdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qbjz Qbk2 Qbk3 Qbk1 Qbk4 Qef Qx2 Qar QT Qfb Qan QaJ Qaj QaC QQ Qa8 QbP Qab Qai Qao QJ Qac QN Qa2 QG QbkL Qtz Qb7z Qbk0 QbkS Q6d QbkV QbqO QbqQ QbqR QbqS QvS Qd0 QbqV QbqY Qbqj Qqp QbqM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Definition destruct_move_site sys lower:Prop:=
forall h site args x body ls rt v z,
reached(Yh guestFn_process_unchecked_system_transaction)sys opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->G x ->Step x ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\YqM x z bs tx msg.

Theorem Yh6i input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yru msg tx s ->Yga s tx ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->
eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G s ->destruct_move_site sys lower ->G t/\YqM s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Yh6C s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec
M(proj1 St)Site Fetch Fr Gap(YcD s ev rec St)Time _ _ Gs Run).
2:{ intros x Old.
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))
as(ws&item&items&Placed&Gap0&Seed&Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_&_&_&_&hp&o&f&w&Lay&_).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here(Gx&Old)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7d start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
assert(Post:G z/\YqM x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(Yh6f s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call(conj R(fun _ _=>eq_refl))). }
exact(Yh6G s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop
root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia)Gx).
- split.
2:{ intros R;exact(Yh6g x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(Yh6J input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(Yh6h x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(Yh6H input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(Yh6M input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(Yh6P input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygtw s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygtu input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygtv input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Yguc input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguk input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygun input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbqk.

Module Qbql.
Import QcB QdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QaA QbMR Qjg Qhh QbV5 Qef QbjJ QbjK Qbd Qar QT QU Qan QrP Qaj QaC QgL QaH QQ Qbb Qai Qbs QJ Qcd QeI Qb9 Qaa Qaij QaI QN QdF Qas QG QaQ Qad Qbt QaW Qcp Q7M QvS Qbic Qbik Qd0.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem Yh6j input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)y ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybu y bs pl rows n bo arr tx log builder msg fence first ->
Ya y(strlit "addr")key ->Ycv bs tx msg fence first y key ->
R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After(Tables&Ix&_)A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:Yd5 y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Small)|now left]. }
destruct(YfZ y bs tx key Ix Mode)as(Kp&Kb).
exact(Ygrc input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(Yk3 y bs tx msg fence first key New Ix)as(Tx&Bl).
refine(proj1(Ygrm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qbql.

Module Qbqm.
Import QcB QdE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qjg QbXS QbYV QbXP QbhK Qhh QbhM QbkG QbkH Qbjz Qbex Qbk1 QRD QfJ Qef QbXO QbYZ QCe Qb6 Qx2 Q7M QbkJ QKq QEl Qar QT QCB QU QcR Qan Qaj Qu4 Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Qaf QJ Qcd Qaa QN QdF QG Qaz Qby Qam QB9 QbLm Q1R Qbk0 Qag QaF QvS Qbql QbqW Q6d Qqp Qd0 QbR QY.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import Qqp QbqJ QbqM QbqK Qbqi Qbj QaI Qac.

Lemma Yh6k {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam x bs pl rows n bo arr tx log builder msg fence first ->
Yam y bs pl rows n bo arr tx log builder msg fence first ->
Yh5x x y bs tx msg ->memaddrs y=memaddrs x ->YqM x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(Y5K x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D(conj R(fun _ _=>eq_refl))).
Qed.

Theorem Yh6l head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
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
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YF origin ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G en ->
(forall u last rv key,reached move en(Yh guestFn_modify_state_commit)u ->
Step u ->R u ->G u ->Ya u(strlit "addr")key ->Ycv bs tx msg fence first u key ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last/\YqM u last bs tx msg) ->
G fin/\YqM en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yy y=Yy x ->
memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(Yu4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>YqM en x bs tx msg/\ Q x/\ Step x/\ R x/\ YK9 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjg.YbF origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qcd.Ya9 start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin/\YqM en fin bs tx msg)by(intros(E&Qf&_);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(YguZ en fin P value M(conj(YyQ en en bs tx msg eq_refl)(conj(LiftG _ M Ge)(conj Initial(conj Live(YuP en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Replay&Qx&Old&Tables&Word);split.
{ refine(YzC en x y bs tx msg Replay _).
exact(Yh6k x y bs pl rows n bo arr tx log builder msg fence first(proj1 Tables)
(proj1(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables))
(Yh5z x y bs tx msg(f_equal fst Same)Domain Byte)Domain). }
split.
{ intros z A B C;exact(Qx z(eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(Y7t origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDp en x y bs tx msg fence first Word(YuP x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Replay&Qx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ pose proof(YH0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(YzC en x y bs tx msg Replay
(Yh6k x y bs pl rows n bo arr tx log builder msg fence first Tables Post
(proj2(Yh65 bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte
(fun a _=>Below a)))Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(Yh6N head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(fun _ _=>False)hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB(Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDp en x y bs tx msg fence first Word(conj _(Yxt x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y4R x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(YgRC x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Replay&Qx&Old&Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb6 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YK9 z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YZ6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgUI input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgpJ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(YzC en x y bs tx msg Replay _).
intros Rx.
exact(proj2(Yh6e x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved(proj1 Tz)Addr Safe Sponge Run Time
(pinned_frame x x z bs tx msg eq_refl(conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _(YQ _ _ _ _ Run Mz)).
destruct(Y6Z origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws&item&items&Placed&Gap&Seed&Prefix).
exact(Yh6j input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time Sponge Before After Tz Addr Safe
(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix))PL O BA LowFloor SP Nib OriginHead(Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(YguX input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YDp en x y bs tx msg fence first Word
(YDp x z y bs tx msg fence first(YuP x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Replay&Qu&Old&Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->
Yow tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb9 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgpM en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycv bs tx msg fence first u key).
{ destruct(YMQ en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yb9 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yb9 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready(Qu u eq_refl eq_refl eq_refl)A Read Run)as(Gl&Repl).
split;[exact(YzC en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _(YQ _ _ _ _ Run Mu)Gl). }
split.
{ pose proof(Ym3 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yk2 origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YDp en u last bs tx msg fence first Word Upper)).
Qed.
End Qbqm.

Module Qbqn.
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
Import QY QpV QbiL QvS QbiM QbiV QbfY QT QU Qan Qap Qm5 QaC Qcb QQ Qa8 Qai QJ Qaa QN QG Qd0 QbiW Qbin QIF Qb6 QbfZ Qhh Qbir Qbiz Qbj2 Qab Qbix Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Yh6m input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->
G en ->Live en ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
Yaj bs tx ->
(YcL bs key \/Ycb en bs tx msg fence first key) ->
Ya en(strlit "addr")key ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin/\YqM en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj(proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(Yb9 en x bs tx msg fence first key ToJournal K0)]. }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygrw start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy&Ly&Regions&Records).
destruct(YgrC start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V Here Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YK8 x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
refine(Ygs2 input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Mx(Yn _ _ _ _ _ _ Site Hit)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Eval _ _).
+intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(YgsG start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End Qbqn.

Module Qbqo.
Import QcB QdE.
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
Import QEh QjA Qbjz Qbk1 QB2 QOL QOk Qef Qb6 Qx2 Qbqm Qbqn QvS Q6d QaF Qd0 Qiz QgZ QeE Qar QT Qah QU Qau Qan QaJ QaT Qaj Qa9 Qm5 QaC QxE Qca Qbk QQ Qa8 Qab Qai Qc8 Qaf Qao Qs5 QJ Qac Qag Qaa QN QdF Qa2 QG Qaz Qby Qbk0 Qqp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh6n input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->YF origin ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqM en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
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
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &limit& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(Yh6l head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0
Ev Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(Y6Z origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh6m input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv
D M(Yn _ _ _ _ _ _ Pro Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.

Theorem Yh6o input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqM x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Yh6n input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgK x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
(proj1(proj1(proj1(proj2(proj2 B)))))Packet L0 PL Out BA Low SP Nib OriginHead FP FB
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz&E).
exact(conj Gz(YzC x y z bs tx msg(YyQ x y bs tx msg eq_refl)E)).
Qed.
End Qbqo.

Module Qbqp.
Import QlK.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcM Qo3 Qbk0 QbkW QbT1 QhF Qb7z QfJ Q6d Qhl Q8t Qx2 Qar QT Qan QaJ QaF QwN QaC Qpd QQ QaL Qai QJ Qaa QN QG QbqI QbqC Qbqk Qbqo QvS Qtz Qd0 QbSx Qbm9 Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh6p cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqM s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc&Marks&_).
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QjA.Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
refine(Yh6i s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
B(Loc ev E)Order Fetch Call PL ltac:(lia)BA ltac:(lia)SP Nib(Ykc input ctxt s0 k sys driver head D Root Path)FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(Y7d start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
exact(Yh6o input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After(Qab.path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time
Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib(Ykc input ctxt s0 k sys driver head D Root Path)FP FB Gx).
Qed.

Theorem Yh6q cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout
L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(Yh6p cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End Qbqp.

Module Qbqq.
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
Import QN Qap Qb8 Qpd QbM Qcg.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaI Qb8R QhE QY QBM QmF Qbz Qb9 Qad QaA Qas QajE QlT.
Lemma Yh6r {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ybz s msg ->YJR s bs tx msg ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya3 s child rec ->Ybg s child msg ->
YtB bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].

unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yx a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yx b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya7 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya7 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Yaa(memory s)msg 152=Yx a)by(change(theWord(Yj s msg 152)=Yx a);now rewrite WordA).
assert(B:Yaa(memory s)msg 160=Yx b)by(change(theWord(Yj s msg 160)=Yx b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y7G s hp a child RA Floor)(Y7G s hp b child RB Floor))))))).
Qed.
End Qbqq.

Module Qbqr.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QjA Qbqp Qb7z QbSx Q6d QbMb QvS QbQ8 QlT Qbha Q8t Qbqq Qx2 Qar Qb8 QY QT Qan QaJ QZ QaF QwN QaC Qpd QQ QaL Qab Qai Qcg QJ Qbz Qaa QN QG Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh6s cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists ev rec,Ya3 t ev rec) ->
YtB bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs(ev2&rec2&Stack).
destruct(Yh6p cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt&Replay).
destruct(Replay(YQz s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post&Pins).
destruct Read as(Loc&Marks&_).
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QjA.Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }

destruct(Ygpp input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P(path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Layout Orders Marks(proj1(proj1 Good)ev E)Call)
as(_&Et&Rt&Saved).
pose proof Stack as(Et' &Rt' &_).
unfold YF in Et,Et';rewrite Et in Et';injection Et' as<-.
rewrite Rt in Rt';injection Rt' as<-.
refine(Yh6r t ev rec bs pl rows n bo arr tx log builder msg fence first
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Ybg,Yaa;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qbqr.

Module Qbqs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeo Q0R Qe2 QY QT QU Qnk QZ Qap QaF QaU Qbq QQ Qbm QeF QJ Qac QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem Yh6t {F} root(start s t:state 64 F)ev msg target r
(P:state 64 F->Prop):
reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YF x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yef(effect_function YcH fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaW o ->P y) ->
(forall mid en z v,evaluate(Ytq,s)=(None,mid) ->Yl en=Yl mid ->reached root start(Yh guestFn_get_account)en ->
Ya en(strlit "addr")target ->P en ->
evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytq,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase Ytq s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase Ytq s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YQ _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y8X s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y8X s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHy]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(Yfau mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YQ _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(YhN(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qbqs.

Module Qbqt.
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
Import Q0R QbEq QkP QbVy Qhh QHK QbgJ Qbfa Qbqs QY QT Qke Qan QZ Qaj Qn5 Qm5 QgL QaU QqH QdH QdX QQ Qvw Qa8 QbP Qbm Qfv Qab Qai QJ QaV Qaa QN QkE QG QEo Qee Qag Qpm QSs QbM Qd8 Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Theorem Yh6u input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
YbY h tx ->
(YcL bs target \/Ycb h bs tx msg fence first target) ->
let P:=fun s=>Yad s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(Yh6t body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yen x y ev(f_equal(@Yy _)F)Buf)|].
refine(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
_)).
exists a,b;exact(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ysl stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
refine(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
_)).
exists a,b;exact(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)).
- intros mid en z v Fee Eq Site Key(Buf&J&Ix&a&b&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->Yad z ev).
{ intro High;apply(YiL en z ev).
- exact(YsV en z _(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yj;unfold YmJ in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:Yd5 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply Keep;intros q Hi Top.
exact(Y2W input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp Top Hi U V Get(N.le_trans _ _ _ Time T)). }
split.
+exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+destruct(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(Iz&Lz).
split;[exact Iz|exists a,b;exact Lz]. }

destruct Live as(_&J0&Ix0&_).
assert(FieldsE:YbY en tx).
{ apply(YhD h en tx Fields).
intros spec I;pose proof(YCe spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ys5 Ytq h mid ev rec 2%nat None eq_refl
Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:YeP h en bs tx msg fence first).
{ apply(Yuy h mid en _ _ _ _ _ Eq).
apply(YgNh Ytq h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(YRA h en bs tx msg fence first target Rec TK)as KeyE.
destruct(Yk3 en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgkW input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)
as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygn2 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj(Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qbqt.
