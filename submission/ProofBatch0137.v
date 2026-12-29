From Candidate Require Import ProofBatch0136 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0035 ProofBatch0061 ProofBatch0053 ProofBatch0046 ProofBatch0028 ProofBatch0021 ProofBatch0062 ProofBatch0026 ProofBatch0022 ProofBatch0006 ProofBatch0002 ProofBatch0076 ProofBatch0057 ProofBatch0055 ProofBatch0054 ProofBatch0070 ProofBatch0025 ProofBatch0013 ProofBatch0047 ProofBatch0001 ProofBatch0011 ProofBatch0003 ProofBatch0039 ProofBatch0038 ProofBatch0014 ProofBatch0024 ProofBatch0040 ProofBatch0063 ProofBatch0087 ProofBatch0134 ProofBatch0125 ProofBatch0075 ProofBatch0085 ProofBatch0088 ProofBatch0077 ProofBatch0135 ProofBatch0056 ProofBatch0041 ProofBatch0034 ProofBatch0065 ProofBatch0036 ProofBatch0074 ProofBatch0129 ProofBatch0067 ProofBatch0080 ProofBatch0103 ProofBatch0082 ProofBatch0045 ProofBatch0104 ProofBatch0010 ProofBatch0066 ProofBatch0078 ProofBatch0081 ProofBatch0084 ProofBatch0126 ProofBatch0091 ProofBatch0004 ProofBatch0090 ProofBatch0086 ProofBatch0064 ProofBatch0058 ProofBatch0089 ProofBatch0127 ProofBatch0095 ProofBatch0118 ProofBatch0043 ProofBatch0071 ProofBatch0073 ProofBatch0051 ProofBatch0072 ProofBatch0044 ProofBatch0114 ProofBatch0069 ProofBatch0115 ProofBatch0068 ProofBatch0029 ProofBatch0120 ProofBatch0019 ProofBatch0116 ProofBatch0052 ProofBatch0133 ProofBatch0105 ProofBatch0132 ProofBatch0130 ProofBatch0131 ProofBatch0119 ProofBatch0060 ProofBatch0059 ProofBatch0032 ProofBatch0018 ProofBatch0093 ProofBatch0094 ProofBatch0098 ProofBatch0092 ProofBatch0049 ProofBatch0005 ProofBatch0020 ProofBatch0050 ProofBatch0037 ProofBatch0079 ProofBatch0112 ProofBatch0111 ProofBatch0042 ProofBatch0009 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0113 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.

Module Qclp.
Import QclB.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QbF Qch QgH QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcJ QiI QaR Qbp Qeh Qavs Qavt QaF Qb7 QaN Qdk QjP Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbI Qap Qg7 QaL QwM Qbh Qbi Qab Qiy Qaq.

Import Q0f Qcf QIp Qcla Qcl0 QCu Qn7 QMA Qb0t QMv QuL Qr0 QaC QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Lemma unique_prepared_driver(sys s t:S):
code sys=Yi ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YCh)prepared=true)
by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in*;set(outside:=outside_driver)in*;set(root:=prepared)in*;set(p:=driver)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YCh)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(Ydb4 mark outside Closed root sys p s
(YTi mark outside Closed root sys p s C Safe A Live)Hit C p t
(YTi mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.

Import QcM Qclo.
Section Origin.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->
wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
w2n log+YJ<=w2n tx ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->
exists launch en mid rv,reached prepared post Ycg launch/\
lower<=clock launch/\Yl en=Yl launch/\
reached prepared post(Yh guestFn_frame_start)en/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
lower<=clock mid/\Yl head=Yl mid/\Yfou en frame/\
live en/\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L(Fee&Fields&Words&Back&Band)At.
destruct(Ycu _ _ _ U P)as(Up&Sp).
pose proof(Yfow input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)D)as Step.
rewrite<-Init in Step.
destruct(Step Up Sp Root Cut Active(proj1 L)Packet Room Run)
as(launch&en&mid&rv&actual&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
assert(Code:code start=Yi)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual(YP _ _ Code _ _ Root)At(Yn _ _ _ _ _ _ Visit Head))as ->.
pose proof(Yn _ _ _ _ _ _ Visit Entry)as To.
pose proof(YaO _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _(conj In _))).
{ pose proof(Y5S _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj(N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg&Cold&Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(YLD _ _ _ launch en In _).
exact(QclS.fee_rows_growth post launch bs tx log msg fence first wide h h(proj1 Reg)Fence HF Below
ltac:(now rewrite(proj1 Cells))Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v&q&_&Place&L0&_).
pose proof(proj1 Reg)as(g&_&_&_&Hp&_&_&B&F&M&J&End&_).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold Yo in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
exact(Yiv0 post launch bs h h v q HF ltac:(lia)ltac:(now rewrite(proj1 Cells))L0 Place w item
(YqH en launch w item Live(f_equal Yy(eq_sym In))
(f_equal memaddrs(eq_sym In))(f_equal be(eq_sym In)))). }
intros a W;rewrite<-(Band a W);destruct W as(_&_&b&len&O&C);exact(Older b len a O C). }
intros i Fit;rewrite<-(Words i Fit).
pose proof(proj1 Reg)as(hp&_&_&_&_&_&_&_&_&Fm&Mf&_).
unfold Yj;apply(Older _ _ _ Fence);unfold YB.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.
End Qclp.

Module Qclq.
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import QxU.

Import QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.

Import alignment.
Import QgH Qci8 QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QclS Qclm QWz Qcln.

Import Qaf QkT QgI QRx QdW Qclp Qcla Qcl0 QIp QuR.
Section Words.
Context {YiC:MessageWords}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_&
(_&_&_&tab&_&_&_&_&Value&Span&_) &
(_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygz4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrn ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yap _ _ Cl(Yg8,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Yka _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Yq3)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qd0 Qan.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qh4.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycg x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Yfou en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->
Live head/\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjL en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeFn en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Yq3)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgG en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yiuz Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaO _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yy SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qh4.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qchy.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yirl input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YirS Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QuR.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.
End Qclq.

Module Qclr.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QbF Qch QgH QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcJ QiI QaR Qbp Qeh Qavs Qavt QaF Qb7 QaN Qdk QjP Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbI Qap Qg7 QaL QwM Qbh Qbi Qab Qiy Qaq.

Import Q0f Qcf QIp Qcla Qcl0 QCu Qn7 QMA Qb0t QMv QuL Qr0 QaC QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import Qfc QbnM QgN QVA.

Lemma Yiv1(sys post:S):
code sys=Yi ->reached Yax sys prepared post ->evaluate(preparation,sys)=(None,post).
Proof.
intros C Path.
destruct(Yh0p sys post C Path)as(mid&Run).
enough(post=mid)as ->by exact Run.
assert(Other:reached Yax sys prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))sys prepared mid).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct prepared_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated YbMx Y1r q))(outside_names YCh)Yax=true)
by(vm_compute;reflexivity).
assert(Hit:YbMx prepared=true)by reflexivity.
set(mark:=YbMx)in*;set(outside:=Y1r)in*;set(root:=Yax)in*;set(p:=prepared)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YCh)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(Ydb4 mark outside Closed root sys p post
(YTi mark outside Closed root sys p post C Safe Path Live)Hit C p mid
(YTi mark outside Closed root sys p mid C Safe Other Live)Hit)).
Qed.
End Qclr.

Module Qcls.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QaqS Qack QZ QaF Qacl QdL Qk1 QmD QNg QaA7 Qbn QPK Qaj Qau Qaa QaM Qai Qav QbT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe3 QXp Q0x QWM QdK Qik Qap QAu QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi Qab QZ QcR QbPd QZb.
Open Scope N_scope.
Import QnX QbPd QaAB QbK QPK QaF QA4 QCW Qe3 QaF6 Qav Qaz Qap QRO QiW QbF QbZ Qjy QdQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa Qav QbT QaL Q0x QNg Qk1 QmD QbAI QXp Qak2 QdK Qik QZL QJJ QaEr QaF3 QPK Qack Qag Qcjc Qcje QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap Qd0 Qan QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA QxU QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QxU QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap QckU Qdk.
Open Scope N_scope.
Import Qcjf QcjQ Qcjg QaE Qat QMP Q1h QHL Q0x QoF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qer.
 
Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:
YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->
Qack.word_locals s ->word_value e=true ->
evaluate(Store(Yfn(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YLh _ e s t None(ev+n2w off)%w 8(Ydx s _ ev off Current)
ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(YdAw s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ylw;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->YF en ev ->Yj en ev 112=panSem.Word msg ->YdS ev ->YH ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached YaY en p s ->Qack.word_locals s) ->Ye0B en a ->
evaluate(YaY,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Ymt F a(memory en a)).
assert(Plan:YdW YaY en P YaY).
{ refine(Yyl YaY en P(YwX a(memory en a))
YYO YbQb _ _ YaY direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YYO in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YwX _ _ s z);[|exact Prior].
exact(Ydk no_reads Yg5 p Pure s z outcome(proj1 Ms)Eval).
+apply YbQa in Stores;unfold P,Ymt in*.
pose proof(proj2(Yak _ _(proj1 active_writer_table)YaY en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YJ5 _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YboV en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeI s ev 72 w Current Slot Read)as Value.
destruct(YbH s z _ _ _ _(Ybd s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvQ in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ymt in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YwX _ _ s z);[|exact Prior].
exact(Ydk _ Yg5(Yh guestFn_frame_state_gas_used)
eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qcls.

Module Qclt.
 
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

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 QkA Qce Qjt QZ QlN QjU QaF QbM Qaj QmU QqQ Qiy QoB Qq5 QbI QaU QQ QbT QaL Qns Qdk Qk1 Qab Qai QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Qik Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa QN QG Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH QxV Qln QcUh QcUg.
Open Scope N_scope.

Local Opaque Yi guestAst evaluate.

Import QbBD QbBK QbVq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Theorem Yiv2 input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
YfI1 ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSg input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YP _ _ C0 _ _ Site).
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(Yiw en msg))as[Quiet|Busy].
- exact(YgNG input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiSi input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->Yd7(w2n w)(globals en) ->Ywz en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfTI input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yd7(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yg8)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfIH input ctxt s0 k site y args ls rt ev a o z D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y1m a Above)Eval Good).
Qed.

 
Theorem Yiv3 input ctxt s0 k lower(x y:state 64 HostMemory.HostMemory)ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1+1) ->Yii start(lower+1) ->
Yiu start(lower+1) ->
reached QG.entry_call start Ycg x ->YF x ev ->lower+1<=clock y ->
evaluate(Qb7.start_call,x)=(None,y) ->
forall i,List.In i[16;112;168;176] ->Yj y ev i=Yj x ev i.
Proof.
intros D start U P Setters Auth Sites At E Time Call i Ii.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YV6 input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Mx);apply(Ycf x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
assert(Wide:w2n ev+280<=18446744073709551616)by(destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;lia).
assert(Ib:i<=232)by(cbn in Ii;intuition lia).
set(a:=(ev+n2w i)%w).
assert(Outside:YeC ev rec a).
{ split;[intros j K Eq;unfold a in Eq;apply(f_equal w2n)in Eq;cbn in K,Ii;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;unfold a in Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
change(memory y a=memory x a).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yet9 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
change(memory last a=memory en a).
destruct(classic(YjL x ev))as[Q|B].
+exact(proj2(YdAB en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Ycg x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Body Do)as T.
assert(Hi:w2n ev<=w2n a)by(unfold a;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
refine(Yiv2 input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qaa.Yn _ _ _ _ _ _ At(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(Y0e en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qclt.

Module Qclu.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QbF Qch QgH QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcJ QiI QaR Qbp Qeh Qavs Qavt QaF Qb7 QaN Qdk QjP Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbI Qap Qg7 QaL QwM Qbh Qbi Qab Qiy Qaq.

Import Q0f Qcf QIp Qcla Qcl0 QCu Qn7 QMA Qb0t QMv QuL Qr0 QaC QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import QgN QVA.


Import QaB Qam Qclr Qclp QclY Qcls Qclt QdD QeC QclJ Qe3 QcGQ Qbo Qah QkT Qb8 Qbz QbF Qch QgH QbnM Qfc.
Import panLang.
Local Opaque evaluate Yi guestAst.

Theorem Yiv4 input ctxt s0 k lower(post last head finish:S)child out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared post ->YF post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
exists x y,reached QG.entry_call start Ycg x/\YF x child/\
evaluate(Qb7.start_call,x)=(None,y) /\Yl head=Yl y/\lower+1<=clock y/\
(forall i,List.In i[16;112;168;176] ->Yj x child i=Yj post child i).
Proof.
intros D start U P Root Active Run Visit DriveRun Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(Yiup _ _ _(YP _ _(proj1 Mp)_ _ Visit)DriveRun)as Time.
pose proof(Y5S _ _ _ _ Visit)as Top.
destruct(YgF _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)
as(s&t&Path&To&_&Actual).
pose proof(path_mapped _ _ _ _ Mp To)as Ms.
destruct(YaD Qb7.start_call Yu8 s t _ eq_refl Actual)as(next&Call&Tail).
assert(Step:reached Ycg s Yu8 next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc1 next back None _ _ Drive)as(q&ds&rt&out0&last0&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycg s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).

pose proof(unique_prepared_driver post head actual(proj1 Mp)Visit(Yn _ _ _ _ _ _ To Rhead))as Heq.
assert(T:lower+1<=clock next).
{ rewrite Heq in Time;change(clock finish+2<=clock next-1)in Time;lia. }
pose proof(Yn _ _ _ _ _ _ Root To)as RX.
destruct(YeHd input ctxt s0 k lower post s D U P Root ltac:(lia)Path)as(Gl&_).
assert(A:YF s child)by(unfold YF;now rewrite Gl).
exists s,next;refine(conj RX(conj A(conj Call(conj _(conj T _))))).
- rewrite Heq;reflexivity.
- destruct(YV6 input ctxt s0 k lower s child D U P RX ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia)A)
as(rec&Fr&Cur&Low&Gap).
rewrite Gl in Cur.
destruct(YfH _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YTO post atmark rec(proj1 Mp)Cur Prefix)as(_&Words).
intros i I;unfold Yj;rewrite<-(f_equal fst Data:memory atmark=memory s);apply Words.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
End Qclu.

Module Qclv.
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

Import Qbg Qqv QY QT Qah QbZ Qda QU Qtm QbPd QnP Q0x QaqS QPY QJJ Qd9 Qau QcR Qce QZ QbF Qap QaG Qak QXp Qbu QaF Qaj QaM QaO Qack QQ QaL QQv Qacl Qdk Qak2 Qe3 QbAI QdL Qd4 Qab Qai QaE Qbn QPK Qf8 QoF Qaf QdK Qik Qao QJ QaV Qbw Qag Qln Qcjg QcUJ QcUL QcUj QcUk QdP Q8M QZL QcD QmD Qaa QN QZb QiW QG Qat Qc0 Qam QbX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:
YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->
Qack.word_locals s ->word_value e=true ->
evaluate(Store(Yfn(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YLh _ e s t None(ev+n2w off)%w 8(Ydx s _ ev off Current)
ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(YdAw s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ylw;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->YF en ev ->Yj en ev 112=panSem.Word msg ->YdS ev ->YH ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached YaY en p s ->Qack.word_locals s) ->Ye0B en a ->
evaluate(YaY,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Ymt F a(memory en a)).
assert(Plan:YdW YaY en P YaY).
{ refine(Yyl YaY en P(YwX a(memory en a))
YYO YbQb _ _ YaY direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YYO in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YwX _ _ s z);[|exact Prior].
exact(Ydk no_reads Yg5 p Pure s z outcome(proj1 Ms)Eval).
+apply YbQa in Stores;unfold P,Ymt in*.
pose proof(proj2(Yak _ _(proj1 active_writer_table)YaY en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YJ5 _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YboV en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeI s ev 72 w Current Slot Read)as Value.
destruct(YbH s z _ _ _ _(Ybd s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvQ in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ymt in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YwX _ _ s z);[|exact Prior].
exact(Ydk _ Yg5(Yh guestFn_frame_state_gas_used)
eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
 
Theorem Yiv5 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSm start lower ->
forall s en fin ev rec v,
reached QG.entry_call start preparation s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->
reached preparation s YaY en ->Yy en=Yy s ->
evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,link_field ev a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Raw prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(YaE _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd9C input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
assert(Auth:forall cell,cell=(ev+n2w 112)%w \/link_field ev cell ->YfBq en msg cell).
{ intros cell Choice te count Te Cnt Pos entry Deleg site s f args b ls rt Hits Here Class Enter.
assert(Off:exists i,List.In i[16;112;168;176] /\cell=(ev+n2w i)%w)by(destruct Choice as[->|F];[exists 112;split;[cbn;auto|reflexivity]|exact(link_field_offset _ _ F)]).
destruct Off as(i&Off& ->).
assert(Roof:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YfXK Ycs entry b _ _(YbK _ _ _ _ _ _ _ _ _ Hits Here Enter)).
refine(YiRc input ctxt s0 k en entry ev msg _ D(Raw prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut))))Hit Deleg
(preparation_depth_arenas start prep en lower M(Yae _ _ _ D)U P Site Time Same)
A(proj1 Fr)Cells V Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Fr);lia.
- apply(Yg54 start en rec _(proj1 M)Hit);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia. }
assert(Init:Qack.word_locals start).
{ change(Qack.word_locals s0);eapply YfBk;[exact D|apply YdAn]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->
YeW b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfBr input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(YdAu QG.entry_call start p x(proj1 M)eq_refl Init(Yn _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YC6 in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(YgR body(set_locals ls(dec_clock x))a(YP _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbu.checked_callee _ _ _ _ _ _(YP _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Yboc en x ev msg site args C V);try assumption.
apply(Yboe en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YdfW start prep en entry lower ev rec a M(Yae _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiRf _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfBm input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away
(YbqL entry a _(path_mapped _ _ _ _ Me R)Ord)
(Yd7H input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.

Theorem Yiv6 input ctxt s0 k lower(p s:state 64 HostMemory.HostMemory)ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
reached QG.entry_call start preparation p ->opened_child_layout p ev ->
evaluate(preparation,p)=(None,s) ->lower<=clock s ->
forall i,List.In i[16;112;168;176] ->Yj s ev i=Yj p ev i.
Proof.
intros D start U P Setters Auth Site Lay Run Cut i I.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
destruct(YaN YI preparation p)as(work&W).
destruct(YBd p s work(proj1 Mp)Run W)as[(Same&_)|(depth&fin&v&j&_&Entry&Body&_&Same&_&_&To)].
- unfold Yj;now rewrite(f_equal fst Same:memory s=memory p).
- destruct Lay as(Fr&Act&rec&Cur&Gap).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yiv5 input ctxt s0 k lower D U P Setters(proj2 Auth)p depth fin ev rec v Site Act Cur Fr Gap To Entry Body ltac:(lia)
(ev+n2w i)%w(ex_intro _ i(conj I eq_refl)))as Keep.
unfold Yj;rewrite(f_equal fst Same:memory s=memory fin),Keep;now rewrite(f_equal fst Entry:memory depth=memory p).
Qed.

 
Theorem Yiv7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->YfBe start lower.
Proof.
intros D start U P Setters(_&Ret).
exact(YiSu input ctxt s0 k lower D U P Setters
(YiSw input ctxt s0 k lower _(fun ev a H=>or_introl H)D
(YiSx input ctxt s0 k lower D U P Ret))).
Qed.
End Qclv.

Module Qclw.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QbF Qch QgH QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcJ QiI QaR Qbp Qeh Qavs Qavt QaF Qb7 QaN Qdk QjP Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbI Qap Qg7 QaL QwM Qbh Qbi Qab Qiy Qaq.

Import Q0f Qcf QIp Qcla Qcl0 QCu Qn7 QMA Qb0t QMv QuL Qr0 QaC QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import QgN QVA.


Import QaB Qam Qclr Qclp QclY Qcls Qclt QdD QeC QclJ Qe3 QcGQ Qbo Qah QkT Qb8 Qbz QbF Qch QgH QbnM Qfc.
Import panLang.
Local Opaque evaluate Yi guestAst.


Import Qclu Qce QcGQ QbJh QaR QaA QY QaC QdD Qclv QxV QdK Qik.
Theorem Yiv8 input ctxt s0 k lower(p post last head finish:S)child out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yb1 start lower ->
reached QG.entry_call start Yax p ->opened_child_layout p child ->
Yj p child 112=panSem.Word msg ->Ybg p child msg ->
reached Yax p prepared post ->YF post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj p msg i) ->
YF head child/\Yj head child 112=panSem.Word msg/\Ybg head child msg/\
Yj head child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Seeds Rp Layout Link Links To Active Run Visit Drive Cut Words.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rp To)as Root.
pose proof(Yiv1 p post(YP _ _(proj1 M)_ _ Rp)To)as Prep.
pose proof(Yn _ _ _ _ _ _ Rp(Yqm p))as Site.
destruct(Ycu _ _ _ U P)as(Up&Sp).
destruct(Seeds lower(N.le_refl _))as(Setters&Auth&Busy&_).
destruct(Seeds(lower+1)ltac:(lia))as(_&Auth1&_).
pose proof(Yiup _ _ _(YP _ _(YP _ _(proj1 M)_ _ Root)_ _ Visit)Drive)as T.
pose proof(Y5S _ _ _ _ Visit)as T0.
pose proof(Yiv6 input ctxt s0 k lower p post child D Up Sp(YiT _ _ Setters)Auth Site Layout Prep ltac:(lia))as Prepared.
pose proof(YhqJ input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
destruct(Yiv4 input ctxt s0 k lower post last head finish child out D Up Sp Root Active Run Visit Drive Cut)
as(x&y&RX&ActiveX&StartRun&Head&Time&Snapped).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(Yiv3 input ctxt s0 k lower x y child D Up Sp(YiT _ _(YiT _ _ Setters))Auth1(Y4f start lower(lower+1)ltac:(lia)Busy)RX ActiveX Time StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yj head child i=Yj p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yj;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yap _ _(proj1 active_writer_table)(Qb7.start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A&B);unfold Ybg in*.
change(theWord(Yj p child 168)=theWord(Yj p msg 152))in A;change(theWord(Yj p child 176)=theWord(Yj p msg 160))in B.
change(theWord(Yj head child 168)=theWord(Yj head msg 152) /\theWord(Yj head child 176)=theWord(Yj head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End Qclw.

Module Qclx.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX Qckg Qchn QclY QdD QQ Qaf Qcf QCu Qr0 Qt5 QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QclZ Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qci8.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 Qcla Qclq Qclp QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~YzJ head ->~YAj head ->
YyI head dir(w2n tx) /\YJT head dir).

Theorem creation_launch_with_layout input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
opened_child_layout after frame ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
Yj after frame 112=Word msg ->Y7 after bs tx msg fence first wide ->
creation_launch_layout ->
creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)
as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&_).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=Yj after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i(proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin
(fun q R=>Names _ q(Yn _ _ _ _ _ _ To R))Rp PX Tx In At Ev T H Geometry Initial Fields
(conj Fee(conj St K)))as(_&F&S0&WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit&Cache).
refine(conj Limit(conj Cache _)).
destruct(Ycu _ _ _ U P)as(Up&Sp1).
pose proof(Yiv8 input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite<-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(YiuY input ctxt s0 k lower after frame msg D)as Links.
rewrite<-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _(Yfoy after bs tx msg fence first wide Tables)).
- pose proof(Y5S _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp&_&_&_&_&_&High&_&_&_&Mf&End&_).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5.
Open Scope N_scope.


Import QfT Qtc Qbp.

Import QwD QlG QmL.

 
Lemma Yiv9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet stop area:
mapped s ->
Yf7 s bs pl rows n bo arr tx log buf ws dir floor fence ->
YdQ s dir(YcW area tx) ->w2n tx<=w2n packet ->
table_heap_frame s t packet stop ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YdQ t dir(YcW area tx).
Proof.
intros M(hp&parts&records&zones&D& (old&fresh&B&T&G&_) &Ix&_)
(h&ps&rs&zs&Alt&Within)Tx[H P Al Span Bl Tr Dom Byte Older]Ac Id.
destruct(Ix hp old fresh(proj1 D)B T G)as(index&Name&_&_&Ready&_).
assert(hp=packet)by(pose proof(proj1 D)as A;unfold Yo in A,H;rewrite H in A;now injection A).
assert(h=packet)by(pose proof(proj1 Alt)as A;unfold Yo in A,H;rewrite H in A;now injection A).
subst hp h.
pose proof Within as(Pieces&Index&_).
assert(Keep:forall b len,Yeo s packet dir ps rs zs b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len I a W;apply Older;unfold YB in W;pose proof(proj1(Pieces b len I));lia. }
assert(New:YaB t stop index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t packet stop _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg Inside;apply Older;unfold YB in Inside.
pose proof(proj1(Index index Name(conj Base(conj W(conj Wide Live)))b len Seg));lia. }
exists stop,ps,rs,zs;split.
- exact(Ypj s t packet stop dir ps ps rs zs Alt M Dom Byte P(proj1 Span) (or_introl eq_refl)Ac Keep).
- exact(Yhat s t packet stop dir ps ps rs zs _ index Alt Within Keep Name Id Ready New).
Qed.
End Qcly.

Module Qclz.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5.
Open Scope N_scope.


Import QfT Qtc Qbp.

Import HostMemory.
Import QdC QaC QmQ Qcly Qh5 Qb4P QbG QaA QaR QPQ Qbp Qje QfT QdV Qd7 Qty Qem QkI QPP Qcj Qb9 QeH QfH Qas Qj5 QaI Qbb Qdf Qa5 Qio QIP Qbd QaW.

 
Definition frozen_piece(s:state 64 HostMemory.HostMemory)dir parts records zones index(b:word 64)len:=
exists hp,Yo s hp/\(Yeo s hp dir parts records zones b len \/YZ index b len).

Import QlG QmL.
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(p:state 64 HostMemory.HostMemory)area:
YbM bs tx log bo arr floor ->
registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->Yby p msg ->
YdQ p dir(YcW area tx) ->
exists parts records zones index,Yqw p dir(w2n tx)parts records zones index/\
(forall b len,frozen_piece p dir parts records zones index b len ->area b len) /\
(forall hp old fresh warm,Yo p hp ->
List.Forall2(YaR p bs)(block_rows++[YaF])old ->
List.Forall2(YaR p tx)tx_rows fresh ->List.Forall2(YaR p msg)message_access_rows warm ->
forall r,List.In r((old++fresh)++warm) ->Ybe p hp r ->
forall b len c k,frozen_piece p dir parts records zones index b len ->YZ r c k ->YU b len c k) /\
forall b len,frozen_piece p dir parts records zones index b len ->
(88<=w2n b/\24<=len/\w2n b+len<=w2n tx) /\w2n log+YJ<=w2n b.
Proof.
intros(_&LogBo&BoArr&ArrTx&Lo) (Runtime&Packet)IndexMsg(top&more&others&zs&Alt&Pieces&Idx&_).
destruct Packet as(hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pack&Warm) &IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold Yo in A,H;rewrite H in A;now injection A);subst top.
pose proof(YhbH p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(Origin:forall b len,Yeo p hp dir parts rs zones b len ->Yeo p hp dir more others zs b len).
{ intros b len P.
apply(Ywn p p hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:Yv1 dir rs zones floor).
{ destruct Floor as(L&R&Z);split;[exact L|split];[intros ad[A _];exact(R ad A)|intros ad k b len[A _];exact(Z ad k b len A)]. }
assert(ReadIx:Ybe p hp index)by exact(YaQ _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
{ intros b len(h&Ptr&R).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct R as[I|I];[exact(proj2(Pieces b len(Origin b len I)))|exact(proj2(Idx index Name Ready b len I))]. }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k(h1&Ptr1&Piece)Seg.
unfold Yo in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as<-;injection Ptr1 as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaR p base)specs xs ->List.Forall2(YaR p base)specs ys ->
List.In x xs ->exists y,List.In y ys/\Yx y=Yx x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaR in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:Yt2 parts records zones r ->Yeo p hp dir parts rs zones b len ->YU b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov&Recs&Zs).
exact(YBW p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A))b len P). }
apply List.in_app_or in In as[In|In].
+assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\Yx y=Yx r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(Ya7 p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:YU c k b len)by(unfold YU in*;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+destruct Piece as[P|P].
*apply TablePiece;[|exact P].
destruct Warm as(_&warm&Wr&All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y&Iy&Ey).
destruct(All y Iy)as(Ry&Sy).
rewrite(Ya7 p hp hp r y R Ry(eq_sym Ey));exact Sy.
*exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len(h1&Ptr1&Piece).
unfold Yo in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as<-.
destruct Piece as[P|P].
+pose proof(Ync p hp dir parts rs zones Meet b len P).
pose proof(proj1(Pieces b len(Origin b len P))).
pose proof(YuU p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+assert(Wide:24<=len).
{ destruct ReadIx as(_&_&Wd& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);clear -P Wd Min.
unfold YZ,YJQ,YtE in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold YcZ,Qas.table_stride in*;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(Yre p hp index b len ReadIx P).
lia.
Qed.
End Qclz.

Module Qcm0.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5.
Open Scope N_scope.


Import QfT Qtc Qbp.

Import HostMemory.
Import QdC QaC QmQ Qcly Qh5 Qb4P QbG QaA QaR QPQ Qbp Qje QfT QdV Qd7 Qty Qem QkI QPP Qcj Qb9 QeH QfH Qas Qj5 QaI Qbb Qdf Qa5 Qio QIP Qbd QaW.


Import Qclz QE5 QcW Qbt QcF Qb1.
Import ListNotations.

Import QlG QmL.
Theorem YivA(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first hp stop(owns:word 64->N->Prop)area:
YfpH s bs pl rows n bo arr tx log buf ws dir floor fence ->
YLW s msg fence first ->
YbM bs tx log bo arr floor ->
YaU s bs tx msg fence first owns ->
table_heap_frame s t hp stop ->w2n hp+96<=w2n stop ->
(forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YdQ t dir(YcW area tx) ->
exists parts records zones index,Yqw t dir(w2n tx)parts records zones index/\
let piece:=frozen_piece t dir parts records zones index in
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) /\
(forall b len,piece b len ->area b len) /\
YaU s bs tx msg fence first(fun b len=>owns b len \/piece b len) /\
Y7 t bs tx msg fence first(Yah(fun b len=>owns b len \/piece b len)hp stop).
Proof.
intros Seed Warmed Bounds0 Tables Frame Room Keys Limit.
pose proof Frame as[Ptr Stop Al Span BG TG Dom Byte Keep].
pose proof(Yczv s t bs tx msg fence first hp stop owns Tables Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep)as After.
destruct(Seed t hp stop msg first _ Warmed Frame Keys(YBM _ _ _ _ _ _ _ After)
(or_intror(conj eq_refl eq_refl)))as(Scan&Index&_).
destruct(scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor hp _ msg fence first _ t area Bounds0 Scan Index Limit)
as(parts&records&zones&index&Frozen&Safe&Clear&SpanR).
exists parts,records,zones,index;split;[exact Frozen|intro piece].
split;[intros b len R;destruct(SpanR b len R)as((_&_&L) &E);auto|].
split;[exact Safe|].
assert(New:YaU s bs tx msg fence first(fun b len=>owns b len \/piece b len)).
{ destruct Tables as(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|R];[exact(Bounds b len I)|destruct(SpanR b len R)as((L&W&E) &_);lia]]].
assert(B:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(T:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(W:List.Forall2(YaR t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
destruct(YczP s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G&_).
rewrite app_nil_r in G;split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(Ready&Away);split;[exact Ready|].
intros b len c k[O|R]Seg;[exact(Away b len c k O Seg)|].
exact(Clear stop old fresh warm Stop B T W r I(YaQ _ _ _(proj1(proj1 G r I)))b len c k R Seg). }
split;[exact New|].
apply YBM.
exact(Yczv s t bs tx msg fence first hp stop _ New Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep).
Qed.
End Qcm0.

Module Qcm1.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5.
Open Scope N_scope.


Import QfT Qtc Qbp.

Import HostMemory.
Import QdC QaC QmQ Qcly Qh5 Qb4P QbG QaA QaR QPQ Qbp Qje QfT QdV Qd7 Qty Qem QkI QPP Qcj Qb9 QeH QfH Qas Qj5 QaI Qbb Qdf Qa5 Qio QIP Qbd QaW.


Import Qclz QE5 QcW Qbt QcF Qb1.
Import ListNotations.


Import Qbv Qbi Qbh QN Qah QMK QJ QclB.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition no_builder_init(f:mlstring):bool:=(YeZ6 f&&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qah.entry_ok(strlit "bal_accounts")no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example YUC:List.forallb(Qah.entry_ok(Yag false)no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key(strlit "bal_accounts")no_builder_init Qbv.YdI=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key(Yag false)no_builder_init Qbv.YdI=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YivB(route t:S)q bs tx log msg fence first packet stop(owns:word 64->N->Prop)dir parts records zones index:
mapped route ->reached Qbv.YdI route q t ->
Yo route stop ->w2n packet<=w2n stop ->
Yqw route dir(w2n tx)parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
Y7 t bs tx msg fence first owns ->
(forall a,Y6P tx log owns a ->memory t a=memory route a) ->
Yqw t dir(w2n tx)parts records zones index.
Proof.
intros M Path H Room Frozen piece Span Sub Packet(hp&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits)Keep.
refine(YOo route t dir _ _ _ _ _ stop hp Frozen M H P
ltac:(pose proof(Fits _ _ Packet);lia) (YbD _ _ _ _ Path)
(Qbh.reached_byte_order _ _ _ _ Path)
(proj2(Yak _ _ account_names_closed _ _ _ _(proj1 M)account_names_route Path))
(proj2(Yak _ _ YUC _ _ _ _(proj1 M)index_names_route Path))_).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo&Hi);unfold YB in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Qcm1.

Module Qcm2.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5.
Open Scope N_scope.


Import QfT Qtc Qbp.

Import HostMemory.
Import QdC QaC QmQ Qcly Qh5 Qb4P QbG QaA QaR QPQ Qbp Qje QfT QdV Qd7 Qty Qem QkI QPP Qcj Qb9 QeH QfH Qas Qj5 QaI Qbb Qdf Qa5 Qio QIP Qbd QaW.


Import Qclz QE5 QcW Qbt QcF Qb1.
Import ListNotations.


Import Qbv Qbi Qbh QN Qah QMK QJ QclB.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcm1 QnJ QcM Qfn.

 
Theorem YivC(route head:S)q(bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop)dir parts records zones index:
mapped route ->reached Qbv.YdI route q head ->
Yo route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
Yqw route dir(w2n tx)parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
Y7 head bs tx msg fence first owns ->
(forall b len,piece b len ->forall a,YB b len a ->memory head a=memory route a) ->
(forall ws item,YaC head ws item ->forall b len,piece b len ->
forall c k,YZ item c k ->YU b len c k) ->
YyI head dir(w2n tx) /\YJT head dir.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet T Keep Away.
assert(AtHead:Yqw head dir(w2n tx)parts records zones index).
{ refine(YivB route head q bs tx log msg fence first packet stop(Yah piece packet stop)
dir parts records zones index M Path H Room Frozen Span(fun b len R=>or_introl R)
(or_intror(conj eq_refl eq_refl)) (Yej head bs tx msg fence first _ owns T _)_).
- intros b len[I|[-> ->]];[exact(Sub b len I)|exact Packet].
- intros a(_&Hi&b&len& [I|[-> ->]] &W).
+exact(Keep b len I a W).
+unfold YB in W;lia. }
split;[exact(YhbK _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(top&New&_&Key&Ready).
exists top,parts,records,zones,index;split;[exact New|split;[exact Key|split;[exact Ready|]]].
destruct Frozen as(hp&Old&_).
intros ws item Live b len P;apply(Away ws item Live b len).
exists hp;split;[exact(proj1 Old)|].
destruct P as[D|I];[left|now right].
refine(Ywn route head hp top dir parts parts records zones Old _ b len D).
intros c k C a W;refine(Keep c k _ a W);exists hp;exact(conj(proj1 Old)(or_introl C)).
Qed.
End Qcm2.

Module Qcm3.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX Qckg Qchn QclY QdD QQ Qaf Qcf QCu Qr0 Qt5 QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QclZ Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qci8.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 Qcla Qclq Qclp QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN Qclx Qcm2 Qclz QfT QclB QcM Qbv Qbp Qad Qaa Qa5 Qaq QaC Qas.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps(piece:word 64->N->Prop):=

forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~YzJ head ->~YAj head ->
(forall b len,piece b len ->forall a,YB b len a ->memory head a=memory post a) /\
(forall ws0 item,YaC head ws0 item ->forall b len,piece b len ->
forall c k,YZ item c k ->YU b len c k)).


Theorem creation_layout_from_steps parts records zones index:
mapped route ->reached Qbv.YdI route Yax after ->
Yo route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
Yqw route dir(w2n tx)parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->
(forall b len,piece b len ->forall a,YB b len a ->memory after a=memory route a) ->
creation_directory_steps piece ->
creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep&Away).
refine(YivC route head driver bs tx log msg fence first packet stop wide dir parts records zones index
M(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Hit Visit))H Before Room Frozen Span Sub Packet
(proj1(proj1 Live))_ Away).
destruct Ready as(_&_&_&_&Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo&Hi);unfold YB in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.
End Qcm3.

Module Qcm4.
 
Import Qb2w Qck1 Qck3 QHL QMP Q1h QcSJ Qbt QaH QsI QaR QLM.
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
Import QaA Qgd Qb8N QbR Qar QY QT QU QdC QbG QZ QaC QQ Qab QdA QJ Qac Qb9 QvV Qb8c QcJ Qb3m QiI Qb8O QiX Qaq QaQ Qad QaW Qct.
Import alignment.
Import QcjQ Qac.
Import lemmas.
Import QAF QSt QHL QMP Qth QkU QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
Import QcTh QciW QayZ Qd5 Qaq QaW Qb9.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct QHL Qbp QaR QvV QQL Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Import Qbj QT.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct QHL Qbp QaR QvV QQL Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Import Qci0 QcjT Qnw QbN3 QQ Qaf Qaa QU QaO QbQ Qb8c QcjU Qb8a Qb2 Qoh Qb8A Qd5 QcTh QayZ Qa5 QRS Qbd QMP Q1h QSt QZN QcjV Qck3 Qck4 Qcjg QckJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QWz QeC Qbk Qcd QMK Qa9 Qir Qaj QaT.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Class ReadPieces:Type:={read_piece:word 64->N->Prop;YWy:word 64->word_lab 64->Prop;read_world:word 64;read_block:word 64}.
Section Reads.
Context {reads:ReadPieces}.
Definition read_names(s:S):=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord read_block).
Definition read_band(log b:word 64)len:=
w2n log+YJ<=w2n b \/(w2n read_world<=w2n b/\w2n b+len<=w2n read_block).
Definition reads_kept(log:word 64)(owns:word 64->N->Prop)(tx:word 64)(s:S):=
(forall b len,read_piece b len ->owns b len/\read_band log b len/\w2n b+len<=w2n tx) /\
(forall b len a,read_piece b len ->YB b len a ->YWy a(memory s a)) /\read_names s.
Definition untouched_reads(log:word 64)(owns:word 64->N->Prop)(s:S)tx fence:=Yo3 s tx fence/\reads_kept log owns tx s.
Lemma read_names_kept(s t:S):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->read_names s ->read_names t.
Proof. intros W B(Ws&Bs);split;[now rewrite W|now rewrite B]. Qed.
Lemma reads_keep(s t:S)log owns tx:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,read_piece b len ->YB b len a ->owns b len ->read_band log a 8 ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
reads_kept log owns tx s ->reads_kept log owns tx t.
Proof.
intros W Bk K(B&V&N0);split;[exact B|split;[|exact(read_names_kept s t W Bk N0)]].
intros b len a P C;destruct(B b len P)as(O&Lo&Hi).
rewrite(K b len a P C O);[exact(V b len a P C)| |].
- unfold YB in C;destruct Lo as[Lo|(Lo&Up)];[left|right];lia.
- unfold YB in C;lia.
Qed.
Lemma block_run(p:prog 64)(s t:S)r:
code s=Yi ->keeps_key(strlit "bs")YeZ6 p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C K Run.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "bs")ltac:(cbn;tauto))as Keys;apply andb_true_iff in Keys as[Closed _].
exact(Yap _ _ Closed(p,s)C K r t Run).
Qed.
 

Lemma world_run(p:prog 64)(s t:S)r:
code s=Yi ->keeps_key(strlit "ws")Ydj p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K Run;exact(Yap _ _(proj1 ws_pointer_after_init)(p,s)C K r t Run). Qed.
Lemma world_reach(p q:prog 64)(s t:S):
code s=Yi ->keeps_key(strlit "ws")Ydj p=true ->reached p s q t ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K At;exact(proj2(Yak _ _(proj1 ws_pointer_after_init)p s q t C K At)). Qed.
Lemma same_journal {guard:word 64->N->Prop} bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YJ<=w2n tx) (s t:S):
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yeg tx log s ->(untouched_reads log guard)s tx fence ->
Yeg tx log t/\(untouched_reads log guard)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Reads).
destruct(Qcjg.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(conj F(conj U(reads_keep _ _ _ _ _ ltac:(now rewrite Gl)ltac:(now rewrite Gl)_ Reads)));intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i) ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
Yeg tx log e ->(untouched_reads log guard)e tx fence ->
Yeg tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L W Wk Fee(St&Reads).
destruct(QSt.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YlE e h0 hp P0 C);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk F _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply J;destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;lia.
Qed.
Lemma fee_links_scratch {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
Y7 e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
(forall w a,FLOOKUP(globals e)(strlit "ws")=Some(ValWord w) ->w2n w<=w2n a ->w2n a+8<=w2n bs ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
Yeg tx log e ->(untouched_reads log guard)e tx fence ->
Yeg tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Wk LowW Fee(St&Reads).
destruct(QZN.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
destruct G as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YlE e h0 hp P0 H);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk K _ Reads)));intros b len a Pc Cw Ow Lo Hi.
destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;[apply O;lia|apply(LowW _ a Wn);lia].
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(YzU in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owns bs 80 ->owns fence(w2n first-w2n fence) ->Yisy s in_block row dst key owns ->
owns tx 72 ->owns log YJ ->
Yeg tx log s ->(untouched_reads log owns)s tx fence ->
Yeg tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Reads).
destruct(QcjV.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I) (block_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(Yird s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I)b len a Ow Cw).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:
Y7 s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log YJ ->
List.In row tx_rows ->record_offset row<>32 ->
Yj s tx(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yb5(record_key_size row)owns key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yeg tx log s ->(untouched_reads log owns)s tx fence ->
Yeg tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Reads).
destruct(Qck3.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M) (block_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(Yird s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M)b len a Ow Cw).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YJ ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yeg tx log s ->(untouched_reads log owns)s tx fence ->
Yeg tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybl s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YitE s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YU4 s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first h top owns log YJ 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yo3 en tx fence).
{ destruct St as(St&_);refine(Yisv s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yj;apply Write;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:reads_kept log owns tx en).
{ pose proof(proj2(proj2(proj2(proj2 St))))as Bn;rewrite Bs in Bn;injection Bn as Bn.
refine(reads_keep s en _ _ _ _ _ _(proj2 St)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- apply Nm;now left.
- intros b len a _ _ _ Lo Hi;apply Write;destruct Lo as[Lo|(Lo&Up)];rewrite<-?Bn in*;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))
as((Lf&Jf) &Sf).
split;[exact(conj(Yce fin t End Lf)(YBr fin t tx log End Jf))|].
change((untouched_reads log owns) (Yl t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
Yis8 e site bs tx msg owns ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
Yeg tx log e ->(untouched_reads log guard)e tx fence ->
Yeg tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L Wk Fee(St&Reads).
destruct(QckJ.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(YlE e h0 hp P0 B);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk E _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply I;lia.
Qed.
Lemma reads_wider(s:S)log(owns more:word 64->N->Prop)tx fence:
(forall b len,owns b len ->more b len) ->untouched_reads log owns s tx fence ->untouched_reads log more s tx fence.
Proof. intros Sub(St&B&V);refine(conj St(conj _ V));intros b len P;destruct(B b len P)as(O&X);exact(conj(Sub b len O)X). Qed.
Lemma reads_narrow(s t:S)log(owns more:word 64->N->Prop)tx fence last:
untouched_reads log owns s tx last ->untouched_reads log more t tx fence ->untouched_reads log owns t tx fence.
Proof. intros(_&B&_) (St&_&V);exact(conj St(conj B V)). Qed.
Lemma reads_return(s t:S)log(owns more:word 64->N->Prop)tx fence(A:Prop):
untouched_reads log owns s tx fence ->A/\untouched_reads log more t tx fence ->A/\untouched_reads log owns t tx fence.
Proof. intros Old(L&New);exact(conj L(reads_narrow s t log owns more tx fence fence Old New)). Qed.
End Reads.

 
Lemma world_order input ctxt s0 k p(x:S)w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ye7 Yd3 ProofBatch0087.Qs5.Y1b ProofBatch0087.Qs5.Yfjf p=false ->
reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->Ya9 start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good Cut At)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Y5l input ctxt s0 k st D Init)as(h&v&b&it&_&_&_&_&_&Work& (Name&_) &_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Init) (proj2 ws_pointer_after_init)Path)),Name in W.
injection W as<-;exact Work.
Qed.

Ltac world_code:=first
[assumption|match goal with M:mapped ?s|- code ?s=_=>exact(proj1 M)end|match goal with M:mapped _|- _=>exact(proj1 M)end].
Ltac YFL:=first
[reflexivity
|match goal with G:globals ?t=_|- FLOOKUP(globals ?t)_=_=>rewrite G,?FLOOKUP_UPDATE;reflexivity end
|match goal with R:evaluate(?p,?s)=(_,?t) |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>
exact(world_run p s t _ ltac:(world_code)ltac:(vm_compute;reflexivity)R)end
|match goal with R:reached ?p ?s ?q ?t|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>
exact(world_reach p q s t ltac:(world_code)ltac:(vm_compute;reflexivity)R)end
|match goal with G:Yl ?t=Yl ?s|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>
change(FLOOKUP(globals(Yl t))(strlit "ws")=FLOOKUP(globals(Yl s))(strlit "ws"));now rewrite G end].
End Qcm4.

Module Qcm5.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgj Qc6 Qbd QT QU Qb3j QcR QQ Qab QdA QdW QWr Qb8c QN QaQ Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3N Qcw QbR QT Qah Qau Qan Qaj QQ QcB Qai Qaf QJ QvV Qcq QaR QN QG Qb3M Qct Qf7 Qgg.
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
Import QaA Qgd QbR Qar QY QT QFr QEP QU QTd QbG QZ QaC QQ Qab QdA QJ QvV Qb8c QcJ Qb3m QiX Qad QaW Qct.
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
Import QaA Qgd Qar QY QT QU QTd QVj QbG QaC QQ Qab QdA QJ Qac Qag QCo Qceh QYg QcJ QiI QJ5 Qad Qbp QB9 Qct QsI.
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
Import Qbp Qu1 Q77 QaR QiC Qyk QbR QQ QN QT Qgy QFF QQJ Qeh Qap QZ QbF Qaq QcJ Qag QbLw Qac QaV Qbw Qao QcR QJ Qaf Qaa Qe8 QdW Qam Qab Qad Qae QU.
Import panProps.
Import Qchw QMv Qr0 QUd Qn7 QuL Qci QdG.
Import HostMemory.
Import QbLm Q1R Q9B QdC QbKu Qh4 Qai QdA Ql7 QqP Qar QG.


Import QHL QMP Q1h QLM QSt QZN QcjV Qci0 Qck4 Qck3 Qcjg Qts QwZ QgG QcJ QXh QcVY Qceh Qcei Qb3N Q1e QWz Qcm4 QuR QclP QclQ QM4 QclR Qdv Qd0 Qaz QcG9 Qcd.
 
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

Definition fee_rows(msg:word 64)(owns:word 64->N->Prop)(tx log fence:word 64)(s:T):=Yeg tx log s/\(untouched_reads log owns)s tx fence.
Definition with_count rn(s:T):T:=set_globals((globals s|+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn))s.

Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) ->with_count rn s=s.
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

Lemma with_count_heap_frame rn(s t:T)hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yo in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn(s:T)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yti s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yo;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count Wk(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By
(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Wk Fee St).
Qed.

Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->
fee_rows msg owns tx log fence(with_count rn s) ->fee_rows msg owns tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _ _);
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:
w2n log+YJ<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

 
Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qdv.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true/\
Qah.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya9 start w) ->
fee_rows msg owns tx log fence en ->fee_rows msg owns tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time WorkEn Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YJ)by(apply Sub;left;left;left;right;right;right;left;right;auto).
pose proof(proj1(proj2(proj2(proj2(proj2 Rows)))))as WorldEn.
assert(Worlds:forall q x,reached getter en q x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord read_world)).
{ intros q x At;rewrite(world_reach getter q en x(proj1 Me)ltac:(vm_compute;reflexivity)At);exact WorldEn. }
assert(WorldMid:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run getter en mid _(proj1 Me)ltac:(vm_compute;reflexivity)Run);exact WorldEn. }
rewrite<-(with_count_same rn mid End WorldMid).
refine(proj1(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked(fun s=>fee_rows msg owns tx log fence(with_count rn s))mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl
D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbK getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcF x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside)(Worlds _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qah.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk(eq_trans(world_run setter call z _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)(Worlds _ _ Inside))).
destruct(YerE getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y2E getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v
(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y2E getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaF dst key(n2w 1)v
(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At)(Worlds _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.Yak _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qah.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At)) (eq_trans(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)(Worlds _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YjQ x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YDq x z a v(proj1 Mx));[|exact Ev].
apply(YDG input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yho child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qah.keeps_key g Yqs child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte
(fun a Low Top _=>Old a Low Top)Below Zk
(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)
ltac:(intros wx a Nwx Lox _ Top;
destruct(WorkEn wx(eq_trans(eq_sym(world_reach getter child en x(proj1 Me)ltac:(vm_compute;reflexivity)At))Nwx))as(Fr0&_&_&nb&Nb&Nr);
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x wx D Origin At
ltac:(intros z0 Nz;pose proof(eq_trans(eq_sym Nb)Nz)as Eqn;injection Eqn as<-;exact Nr))as(nib0&Bound0&Gap0);
rewrite Bound in Bound0;injection Bound0 as<-;
destruct Kind as[->| ->];
[apply(YjQ x z a v(proj1 Mx));[|exact Ev];
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia
|apply(YDq x z a v(proj1 Mx));[|exact Ev];
apply(YDG input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia])Fee St).
- rewrite(with_count_same rn en Count WorldEn);exact Rows.
Qed.

Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
Ybt en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YC3 s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YUo s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym3 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:Ybt u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yerf en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyE en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yx1 en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yvy tab key val value Mu Region
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After
ltac:(unfold Yvy,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval
(proj1 W)(proj2 W)).
- pose proof(YO9 u v value Mu(Y8q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZx en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:YeH(strlit "get_account")=true/\
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb5 20 owns sender ->Yb5 20 owns recipient ->
(forall u,reached move en commit u ->Ybt u log) ->YbM bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya9 start w) ->
fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut WorkEn Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
assert(Below:w2n log+YJ<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J W0.
split;[exact(YOb u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YgG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J W0 Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaO _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb5 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YQ9 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YMQ en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YQ _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl
D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub
(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)
(fun w Nw=>WorkEn w(eq_trans(eq_sym(world_reach move getter en u(proj1 M)ltac:(vm_compute;reflexivity)At))Nw))Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yiun en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J W)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbK _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.

End Reads.
End Qcm5.

Module Qcm6.
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import QxU.

Import QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.

Import alignment.
Import QgH Qci8 QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QclS Qclm QWz Qcm4 Qcm5.

Import Qaf QkT QgI QRx QdW Qclp Qcla Qcl0 QIp QuR.
Section Reads.
Context {reads:ReadPieces}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_&
(_&_&_&tab&_&_&_&_&Value&Span&_) &
(_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygz4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrn ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yap _ _ Cl(Yg8,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Yka _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl)) (All(strlit "ws")ltac:(cbn;tauto))ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Yq3)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qd0 Qan.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qh4.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycg x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Yfou en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->
Live head/\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjL en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeFn en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Yq3)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgG en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yiuz Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl)) (Keys(strlit "ws")ltac:(cbn;tauto))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaO _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yy SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qh4.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qchy.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yirl input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YirS Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QuR.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0
ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);
pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count World0))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log) (set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.

End Reads.
End Qcm6.

Module Qcm7.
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
Import QcM QfJ QHB QbR QY Qac Qb9 Q4b QaR QN Qaq Qas Qy6 Qad Qa5 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QhF QV5 QZ QaH QcL Qoi.

Lemma YivD(s:S)w bs item:
YaC s w item ->Ycd s w bs ->
w2n w+40<=w2n(Yx item) /\w2n(Yx item)+88<=w2n bs.
Proof.
intros(h&_&_&_&_&_& (_&Slot) &_&Low&_)
(lo&hi&_&tab&bound&kinds&live&child&Cell&End&_).
unfold Yj in Slot;rewrite Slot in Cell;injection Cell as<-;auto.
Qed.

Lemma YivE(s t:S)w bs item:
YaC s w item ->Ycd s w bs ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) ->
(forall a,w2n w<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
forall v q,YaC t v q ->v=w/\q=item.
Proof.
intros L P Key Keep v q T.
destruct(YivD s w bs item L P)as(Low&High).
destruct L as(h&_&_&_&_&_& (_&Slot) &_&_&R).
destruct T as(k&_&_&_&_&K& (_&Q) &_&_&Ready).
rewrite Key in K;injection K as<-;split;[reflexivity|].
assert(E:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
Yj t b i=Yj s b i).
{ intros b i A B;unfold Yj;apply Keep;
rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
rewrite E,Slot in Q by lia;injection Q as Addr.
rewrite<-(YqK t k q(YaQ t k q Ready)),
<-(YqK s h item(YaQ s h item R)).
unfold YBH,YNP.
rewrite<-Addr;now rewrite !E by lia.
Qed.
End Qcm7.

Module Qcm8.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX Qckg Qchn QclY QdD QQ Qaf Qcf QCu Qr0 Qt5 QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QclZ Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qci8.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 Qcla Qclq Qclp QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN Qclx Qcm2 Qclz QfT QclB QcM Qbv Qbp Qad Qaa Qa5 Qaq QaC Qas Qcm3 Qcm4 Qcm6.

Import Qcm7 Qoi QhF QfJ Qac QMv.
Lemma YivF(s:S)bs tx msg fence first(wide:word 64->N->Prop)world item:
Y7 s bs tx msg fence first wide ->
wide(n2w 88)(w2n bs+80-88) ->YaC s world item ->Ycd s world bs ->
Y7 s bs tx msg fence first
(fun b len=>wide b len \/ (b=world/\len=w2n bs-w2n world)).
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&F&M& (Rows&Pairs) &ND&Size)Prefix L P.
destruct(YivD s world bs item L P)as(Low&High).
destruct L as(_&_&_&_&W&_).
assert(Min:88<=w2n world)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
exists h,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj O(conj F(conj M(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Rows r I)as(R&Q);split;[exact R|].
intros b len c k[X|[-> ->]]Seg;[exact(Q b len c k X Seg)|].
specialize(Q _ _ c k Prefix Seg);unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Q;lia.
- intros b len[X|[-> ->]];[exact(Size b len X)|lia].
Qed.

Lemma YivG(s:S)msg tx fence frame(wide ext:word 64->N->Prop):
(forall b len,wide b len ->ext b len) ->
transfer_fields s msg tx fence frame wide ->transfer_fields s msg tx fence frame ext.
Proof.
intros Sub(Rows&Slot&Src&Dst).
assert(G:forall addr,Yb5 20 wide addr ->Yb5 20 ext addr).
{ intros addr(B&K);split;[exact B|];intros a W;destruct(K a W)as(b&len&O&C);exists b,len;exact(conj(Sub b len O)C). }
split;[exact Rows|split;[exact Slot|]];destruct Src as(x&X&LX);destruct Dst as(y&Y&LY).
split;[exists x;exact(conj X(G x LX))|exists y;exact(conj Y(G y LY))].
Qed.
End Qcm8.

Module Qcm9.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX Qckg Qchn QclY QdD QQ Qaf Qcf QCu Qr0 Qt5 QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QclZ Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qci8.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 Qcla Qclq Qclp QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN Qclx Qcm2 Qclz QfT QclB QcM Qbv Qbp Qad Qaa Qa5 Qaq QaC Qas Qcm3 Qcm4 Qcm6 Qclo Qcm8 Qcm7 Qoi.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k(piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
(forall b len,piece b len ->wide b len) ->
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->YhV after b len) ->
creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.

pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)
as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&Same&Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(proj1(proj2 Initial))as(world&item&_&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&W&_).
destruct(YivD en world bs item Cache Place)as(Low&High).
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
pose proof(YivF en bs tx msg fence first wide world item(proj1(proj1 Initial))Prefix Cache Place)as Large.
pose proof(@creation_started_reads R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room(fun b len I=>or_introl(Cover b len I))Origin
(fun q R0=>Names _ q(Yn _ _ _ _ _ _ To R0))Rp PX Tx In At Ev T H Geometry
(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial))
(YivG en msg tx fence frame wide ext(fun b len I=>or_introl I)Fields)
(conj Fee(conj St K)))as(_&_&_&_&Final&Key&_).
split.
- intros b len I a A;destruct Ready as(_&_&_&_&Kept).
destruct(Span b len I)as(Lo&Hi);unfold YB in A.
assert(Band:Y6P tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a(or_introl I)A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world(w2n bs-w2n world)a(or_intror(conj eq_refl eq_refl)));unfold YB;lia. }
destruct(YivE en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item(Same world item Cache)).
Qed.
End Replay.
End Qcm9.

Module QcmA.
Import panLang.
Import Qchn Qwy QcjN QcjK QciB Qb5u Qb5q Qcjf Qby Qcjb QiK QgZ Qcr QaC Qao QnP QcjQ Qcjg Q91 QaU QJ Qag Qfc Qcjh Qbpz QcSJ Qgd QS4 Q1h QMP QHL QiD QaI Qcji Qcho Qxs QMV QBD Qdk QaL Qct Qr0 QaF Qar Qcjj QqP QhQ Qcka QckU Qd0 Qan Qaz QzG QEp Qcje QAF QrN QPQ QMA QP8 QCu QdC QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qfc QdQ Qe3 Qa7 QaL Qav3 Qh4 QiI QaR QiC Qyk QaA QbG Qar QgE Qad Qu1 Q77 QY Qab QZ Qbp QfP Qae Qai Qcf Qaj QT QN QU QaQ Qas Qbt QaI Qbj Qks QcJ.
Open Scope N_scope.


Import HostMemory.
Import QbJh QMv Qn7 QuL Qchm Qah Qm1 Qax Qcc.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynj Ych=true.
Proof. vm_compute;reflexivity. Qed.

Theorem process_cache_from_tail(Post:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop),
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ych en msg packet ->reached QG.entry_call start Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
Ym6 en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached Ych en Yax after ->table_heap_frame en after hp hp ->
(forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->YlX after frame ->Yj after frame 112=panSem.Word msg ->
Ydc after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
Ym6 after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Post last) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered
Origin Root Run Cut Name MsgEnd Span(Group&Catalog)Seed Live Tail PostFrame.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&
_&_&_&_&_&_&_&Fits).
destruct(Ycu _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yh5O input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgG en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _ Root)open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)
as(Cold&Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link
(Handles(Yfoy en bs tx msg fence first owns Group))MsgEnd Span After Cold Current).
Qed.

Import QWJ QeW QbR.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci8 Q6Q QcZS Qcc7 Qcc8 Qcij Qckg Qckh QTT QMD Qcky QcjC Qcl1 Qckm QbI Qau Qcl4 QcJZ QTm QQg QNS Qni QIR QhH QLM Qqy Qbv QxJ Qauq QaF2 QaY QCR Qgd QdC Qcl8 QcR QcI Qcl9 QCy Qct QiD Qb3o QaL QclA Qclb QCu QCo.

Import QcG1 QB4 QaN QjP Qdn Qfn Qcl0 Qcll QclV Qcla Qclx Qt5 QmF Qclz QfT Qcly Qcm0 Qcm1 QclB Qcm3 QlG QmL Qcm9 Qclo Qoi.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YivH(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ych en msg packet ->reached QG.entry_call start Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
Ym6 en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
forall after last hp,reached Ych en Yax after ->table_heap_frame en after hp hp ->
(forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->YlX after frame ->Yj after frame 112=panSem.Word msg ->
Ydc after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
Ym6 after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Yeg tx log after ->Yo3 after tx fence ->
(depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after last frame).

Definition YivI site ls ret val:=
Yile start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
Ym6 site bs pl rows n bo arr tx log buf msg fence first ->
YdV start entry bs arr ->Yeg tx log entry ->
(sourceBase<=w2n ptr ->YivH entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->YdQ entry dir(YcW(YhV entry)tx) /\Ybz entry msg/\
ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1))).


End Children.

Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame(ready:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->Ybc start pl ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbM bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet/\
((YzJ head \/YAj head ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower Yax after msg packet D AfterOrigin)
as(output&InitOut&FromOut).
pose proof(Yn _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower Yqx).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YXp input ctxt s0 k lower Qcx.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcx.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YisL start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YisM input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ DriverAt Hit))M Seeds
(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead))DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo)
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish
(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)
HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
refine(Qcli.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
Qed.

Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->Ybc start pl ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbM bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame(fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import QZ QcJ.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop)frame(x h t:S)hp:
YbM bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
Yaw x ->YpD x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k QclD.YiuG ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live(_&_&_&key&Field&Query)Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(YgG h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables&Reg).
split.
- refine(Qcks.Yitr _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(Qcks.Yitq _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq(conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(Yej t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top&_&_&_&Ptr&_&_&_&_&_&Fit&EndHeap&_).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
unfold Yj;rewrite(table_older_words _ _ _ _ Heap)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal(@memory _ _)Eq:memory h=memory x).
Qed.

Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
YkF bo arr pl rows n bs(fun c=>c=ws)site ->
YIw site ->YivI start lower bo arr pl rows n bs ws site ls ret val ->
wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
assert(FeeStart:Yeg tx log s).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&_).
destruct(FeeSite bs tx log Bs Ts(proj1(proj1 Journal))ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Yce site s eq_refl Ln)(YBr site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process&Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Layout as(_&_&_&_&_&Sk0&Log0&_).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ pose proof Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J&Cap&_&After&_).
change(FLOOKUP(globals site)sk_key=Some(ValWord(YE bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as<-;rewrite Log0 in J;injection J as<-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0&LB0&BA0&AX0&_).
destruct(Create Zero)as(Limit&Order&Roots&Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_&_&_&_&_&_&_&_&TxFit&Fence&_).
pose proof Layout as(_&_&_&_&_&_&_&_&EntryCatalog).
assert(RouteLimit:YdQ route dir(YcW(YhV s)tx)).
{ refine(Yiv9 s route bs pl rows n bo arr tx log buf ws dir floor(w2n fence)packet stop(YhV s)
(path_mapped _ _ _ _ M At)EntryCatalog Limit ltac:(lia)Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(YivA site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(YhV s)
Seed Warm(proj2 Journal)Tables SiteFrame Span(fun k I=>Keys k(or_intror(or_intror I)))RouteLimit)
as(parts&records&zones&index&Frozen&PieceBounds&Protected&Big&Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->YhV route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world&item&_&Place&L0&_).
refine(Yiv0 s route bs packet stop world item Prefix ltac:(lia)_ L0 Place w q Z).
apply GKeep;unfold Yrn;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in*.
set(base:=Yah extended packet stop)in*.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)
route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yero route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack(FeeCreation&J0&DeployKeep)Ln Bag.
pose proof(Yn _ _ _ _ _ _ Outer To)as Path.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))). }
assert(Nm:Ybt en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(Ymb Ybf s _ en log(proj1 Ms)
ltac:(split;vm_compute;reflexivity) (Yn _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL&LB&BA&AX&AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base
M(Yae _ _ _ D)U P Root(proj2 Journal) (or_intror(conj eq_refl eq_refl))Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(YbK _ en _ st(strlit "process_message")_ Ych ls0 rt0 Rst
ltac:(split;reflexivity)Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower Ych call msg packet).
{ destruct Src as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->base b len).
{ intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall&LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BL ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 TablesCall)
(or_intror(conj eq_refl eq_refl))Span Before)as(BagCall&CC&PC&PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet/\
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(Q&R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(Qclg.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(proj2 Journal)x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(Yn _ _ _ _ _ _ Root VisitCall)Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide&Inc&Group&Env&Empty0&Zero0&Placement&Transfer&MsgKeep&ReadKeep).
assert(WrapperKeep:forall a,Qaq.YB msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a(or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qaq.YB in W;lia. }
assert(BK:w2n bs+80<=w2n(YE bs)).
{ apply YlF;destruct(proj1 Reg)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:Yvd tx log fence after).
{ refine(QclS.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall)_ HF ltac:(lia)_ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold Y3k;cbn;tauto. }
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached Yax after p a ->Ybt a log).
{ intros p a Hit;refine(Ymb QcI.creation_body en p a log(YP _ _(proj1 M)_ _ Root)
ltac:(split;reflexivity) (Yn _ _ _ _ _ _ VisitCall(Yn _ _ _ _ _ _ Visit0 Hit))Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->YhV after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world&item&_&Place&L0&_).
pose proof(proj1 TablesCall)as(g&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold Yo in Ptr,P0;rewrite P0 in Ptr;injection Ptr as<-.
refine(Yiv0 call after bs hp hp world item HF ltac:(lia)_ L0 Place w q Z).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k(frozen_piece route dir parts records zones index)D eq_refl U P Seeds NibOrder Sponge PlBs
(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0
(fun b len W=>Inc b len(or_introl(or_intror W)))PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
route parts records zones index(path_mapped _ _ _ _ M Visit)
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)
ltac:(lia)ltac:(lia)Frozen PieceBounds(fun b len W=>Inc b len(or_introl(or_intror W)))
(Inc _ _(or_intror(conj eq_refl eq_refl)))_ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo&Hi);unfold Qaq.YB in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia)ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia)Names0 Order WrapperKeep Placement Transfer Launch)
as(Drive&Inactive).
assert(Bundle:YpD after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world&kb&X&Old);exists world,kb,X.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YiUB call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X
Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post
input ctxt s0 k after last0 fr D eq_refl U P Seeds(proj2 Journal)Orig0(Names0 _)At0 Layout0 Link
(path_mapped _ _ _ _ M At0)Named0(proj1(proj2 Layout0))Run0 Cut0(Inc _ _(or_intror(conj eq_refl eq_refl)))
Before0(conj(conj Group(proj2 Reg0))(conj Cold1 Current))Transfer Size NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
Protect Env Empty0 Zero0 Placement(Yty call after bs tx msg fence first base hp hp(proj1 TablesCall)HF LinksCall)
Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
(creation_prepared after msg tx log fence fr wide)D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)Names0 Orig0 At0 Before0 Protect Drive
post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit&Result).
assert(Early:YzJ head \/YAj head ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)
as((Caller&JournalH) &Untouched&SameTarget).
pose proof(Names0 _ head(Yn _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
split.
- exact(conj Caller(YirN head bs pl rows n bo arr tx log buf msg fence first ltac:(lia)
(YlF bs ltac:(lia))ltac:(lia)NamesH Untouched JournalH(proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_&_&_&dst&WordAt&Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre& (Rt&Ct) &Key).
exact(conj Exit(conj Pre(conj(conj(Yej finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr
x h t top(proj2 Journal)Inc(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output&Out0&Sub).
assert(J:Ybt call log).
{ refine(Ymb QcI.creation_body en _ call log(YP _ _(proj1 M)_ _ Root)_ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_ ltac:(lia) (proj2 Journal)J
(ex_intro _ output(conj Out0(Yn _ _ _ _ _ _ Sub Hit)))
(Yn _ _ _ _ _ _ Root Hit)Room).
intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet
M(Yae _ _ _ D) (YeE input ctxt s0 k _ _ en _ D Root(or_introl eq_refl))
U P Root Ex ltac:(lia)Name
Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(Path:reached YdI route(Yh guestFn_account_deployable)en)
by exact(Yn _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len/\Qaq.YB b len a).
{ intros a[W|(_&Hi&b&len&R&W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qaq.YB in*;lia].
- destruct R as[R|[->_]];[now exists b,len|unfold Qaq.YB in W;lia]. }
split.
1:{ pose proof(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call)as Operand.
destruct Geometry as(BL&LB&BA&AX&_).
refine(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_(Yn _ _ _ _ _ _ Visit Path)Room _
KeyStart KeyLog ltac:(lia) (proj1 Operand)Reg Ex ltac:(lia)_).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- intros p l[R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world&item&_&_&_&_&G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(YLD _ _ _ route en eq_refl _).
refine(QclS.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
+left;right;auto.
+apply GKeep;unfold Yrn;cbn;tauto.
+exact(YLD _ _ _ s site eq_refl(conj FeeStart(Yiss s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended
(creation_watch msg log packet base)D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros a[[L H]|[L[H _]]];lia)
(fun b len R=>or_introl(or_introl(or_introl R)))Saved en mid v packet stop
_ _ _ _ Null _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span ltac:(intros a[[L H]|[L[H _]]];lia)Reg).
- exact(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- exact(Yeon site route ls tx msg bs fence first packet stop extended Storage Cold Tables
ltac:(left;left;left;left;left;right;right;right;right;right;auto)Prefix Room).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J&Cap);unfold Ybt;rewrite !GKeep by(unfold Yrn;cbn;tauto);exact(conj J Cap).
- exact(YhpF site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Null).
- exact(YhpG site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(Yhp2 route en _ _ _ _ _ eq_refl(Yg5L site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))
_ _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span Reg _ _ Prior).
- exact(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J&Cap);unfold Ybt;rewrite !GKeep by(unfold Yrn;cbn;tauto);exact(conj J Cap).
- exact(YhpG site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- exact(Yce route en eq_refl(Yhxs s route bs tx msg fence first packet stop extended Tables Prefix(proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
destruct(YiLf s bs pl rows n bo arr tx log buf msg fence first extended Tables
(fun b len R=>or_introl(or_introl(or_introl R)))LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)
Jnames Storage(proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiUB s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail(fun x=>process_cache_exit start x bs arr tx msg fence first packet)input ctxt s0 k lower bo arr pl rows n bs ws D U P
en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior Live
after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current)as Sites.


assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(Yirh s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cold Storage SendCell Al(or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)
PtrLow PtrEnd _ Heap(proj1 Init)HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false] ->
FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(YfpJ site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more
Seed Warm SiteFrame HF(fun name I=>Keys name(or_intror(or_intror I)))Names(proj1 Reg)
(or_intror(conj eq_refl eq_refl)))as(Scan0&_).
pose proof Layout as(_&_&Ptr24&_&Geom&SkSite&LogSite&_).
assert(BSKey:w2n bs+80<=w2n(YE bs)).
{ apply YlF;destruct(proj1 Init)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
assert(Recipient:YrF site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(Yepf site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold Yo in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as<-.
pose proof(Yepf en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(YfpK site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfpL site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfpL en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h&_&_&_&PtrH&_&Max&_).
unfold Yo in PtrH;rewrite HpStop in PtrH;injection PtrH as<-;exact Max. }
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Yka _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin
ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Scan0 Current
(proj2 Journal)Before(fun p z R=>JournalAt p z(Yn _ _ _ _ _ _ Visit R)) (Yit0 s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_&LB&BA&AT&_);lia)Joint)as(Loop&ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound
AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields))Dispatch)as Depth.
assert(InitialStorage:Yo3 after tx fence).
{ refine(Yist s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:Yeg tx log after).
{ destruct Owned as(world&item&_&_&_&_&G).
pose proof(Yisz site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count
(conj(Yce s site eq_refl(proj1 FeeStart))(YBr s site tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yisz en after bs tx log msg fence first stop stop more(proj1 Init)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y3k;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))ltac:(lia)ReplayLoop)as Replay.
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame
D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ Visit Hit))AfterOrigin AtAfter Before _ Drive).
intros b len[Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_&LogEnd&BoEnd&ArrEnd&_).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more
ltac:(lia)after depth finish handler v(proj1 Reg)FeeAfter InitialStorage Hit Same Md Active Rec Cells Data
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))DepthBody DepthCut DepthFr
(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame
D eq_refl AtAfter AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right])
(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx U P ltac:(lia)FloorBound
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)
Layout0(proj1(proj2 Layout0))Md Hit Same BSKey KeyLog ltac:(lia)
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Order Depth Replay Nonempty))as((Links&Owner) &StH).
pose proof(Yisq handler bs arr tx log Owner)as Clear.
assert(ActiveH:Yam handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd0 handler bs tx msg fence first more _
(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(Yisr handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ActiveH ltac:(lia)ltac:(lia) (JournalAt _ _(Yn _ _ _ _ _ _ Visit To))StH Owner)as(address&LiveH).
destruct Saved as(bank&Bank&_).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet
(path_mapped _ _ _ _(path_mapped _ _ _ _ M AtAfter)To) (proj1 Layout0)EvH MsgH Bank Links(proj2 Journal)
LiveH Clear Eval(proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds(proj2 Journal)AfterOrigin(fun z R=>JournalAt _ z(Yn _ _ _ _ _ _ Visit R))AtAfter Layout0 Link
(path_mapped _ _ _ _ M AtAfter)Named(proj1(proj2 Layout0))Exec T
(or_intror(conj eq_refl eq_refl))Before(conj Reg(conj Cold0 Current))Fields(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Scan0 _(system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Children).
intros b len[I|I];[left;left;now left|now right].
Qed.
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
Import QaB QT Qaag QU QagN QagO QZ QaK QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qdd Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).

Import HostMemory.
Import QagP Qchl QeW QagM Qou QdS Qcr Qcc QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Clear.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdV start x bs arr).
Local Abbreviation Found:=(YirL start bs arr).



End Clear.
End QcmB.

Module QcmC.
Import Qao.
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
Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Import HostMemory.
Import QagO Q2C QeW QtY QagM Qou QdS Qcr Qcc QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qchl QcmB Qb1i Qko Qbw Qbq QAv.
End QcmC.

Module QcmD.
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
Import QbK QT QagO Qgh Qdo QaO QQ Qab Qaf Qac QaS Qfd Qeu QN Qxo Qam.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation get_body:=(Yh guestFn_get_account).

Import HostMemory.
Import QagQ Qchl QeW QtY Qcc Qek Qou QdS Qcr ProtectedGlobal Qa3 Qah QaK QaG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Section Lookup.
Context(start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdV start x bs arr).
Local Abbreviation Found:=(YirL start bs arr).









End Lookup.
End QcmD.

Module QcmE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaO QfF Qeu Qbg QcD Qac QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaeI QQ Qag.
 
Section Effects.
Variable writer:funname->bool.
Fixpoint pure_callee(fuel:nat)(f:funname):bool:=
writer f||bool_decide(f=strlit "trap_with") ||arithmetic_reader 8 f||
match fuel with O=>false|S d=>match FLOOKUP Yi f with
|Some(_, (b,_))=>checked_frame_control(fun _=>false)(pure_callee d)b|None=>false end end.



End Effects.
End QcmE.

Module QcmF.
Import Qao.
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
Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Import HostMemory.
Import QagO Q2C QeW QtY QagM Qou QdS Qcr Qcc QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qchl QcmB Qb1i Qko Qbw Qbq QAv.


Import QcmC QcmD QcmE QaeI Qeu Qag.
Section Mutations.
Context(start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdV start x bs arr).








End Mutations.
End QcmF.

Module QcmG.
Import SourceSemantics.
Import Qf3 QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

Import Q0i QcS QLm Qko QAv QZ Qou Qcr.

Import Q2G Qaz Qby QdI Qa7.
 
End QcmG.

Module QcmH.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Theorem YivJ input ctxt initial k caller s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start Yeu caller ->
reached Yb0 caller(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.

Proof.
intros D start Root At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst initial D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:Ye7 Yd3 YcPo YMJ Yeu=false)by(vm_compute;reflexivity).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
refine(YiTa input ctxt initial k Yem st s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D _ Visit _).
- intros p u Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _
(YP _ _ C _ _ Visit)Stable Route)).
exact(Y20 input ctxt initial k st D Visit).
- destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YP _ _ C _ _ Root)as Cc.
destruct(Yf8 YdWp(fun _=>false)YdWq Decl Parents Yb0 caller s query Cc Good Off At Mark)
as(p&u&Seen&_& [No|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate No|].
exact(Yn _ _ _ _ _ _ From(Y6E YIW Yeu caller p u f args query ls rt Seen Here Enter)).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmH.

Module QcmI.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcmH Qchl Qol QaQ Qdc Qbt Qbd Qbb QaA QcF Qa5 QaO Qbj QbA Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmI.

Module QcmJ.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcmH Qchl QcmI QagO QcL QoG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmJ.

Module QcmK.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcmH Qchl Qol QaQ Qdc Qbt Qbd Qbb QaA QcF Qa5 QaO Qbj QbA Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcmI Qb85 QgD QoX Qm1 Q6i.


Import QuD Ql2 QFp QR1 Qcp QpK.

Definition YivK r hp key:=
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YJF tab(array_order a)(YcZ a)key hp size \/
YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key size.
End QcmK.

Module QcmL.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcmH Qchl Qol QaQ Qdc Qbt Qbd Qbb QaA QcF Qa5 QaO Qbj QbA Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcmI Qb85 QgD QoX Qm1 Q6i.
End QcmL.

Module QcmM.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf QagU Qdx QcY QaC QeE Qac Qagg QagV QaeI Qeu.
Local Opaque guestAst Yb0.
Import QbWk Qagf.

Import HostMemory.
Import QeW Q2C Qeu Qth QH3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition journal_increment(p:prog 64):bool:=
match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
End QcmM.

Module QcmN.
Import SourceSemantics.
Import Qf3 QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

Import Q0i QcS QLm Qko QAv QZ Qou Qcr.

Import Q2G Qaz Qby QdI Qa7 QgO QaC Qth.
End QcmN.

Module QcmO.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf QagU Qdx QcY QaC QeE Qac Qagg QagV QaeI Qeu.
Local Opaque guestAst Yb0.
Import QbWk Qagf.

Import HostMemory.
Import QeW Q2C Qeu Qth QH3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcmM QcmN Qchl Qic Qaah QaxC QgO.
End QcmO.

Module QcmP.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN.
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcmH Qchl Qol QaQ Qdc Qbt Qbd Qbb QaA QcF Qa5 QaO Qbj QbA Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcmI Qb85 QgD QoX Qm1 Q6i.


Import QuD Ql2 QFp QR1 Qcp QpK.


Import QcmK QcmL QbWk QcmO Qchl Qeu Qac QcL QoG QcmJ Qcc.
End QcmP.

Module QcmQ.
Import Qao.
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
Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Import HostMemory.
Import QagO Q2C QeW QtY QagM Qou QdS Qcr Qcc QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qchl QcmB Qb1i Qko Qbw Qbq QAv.


Import QcmC QcmD QcmE QaeI Qeu Qag.

Import SourceSemantics.
Import QcmF QcmG Qa7 QG.

Import QcmJ Qai Qay QaN QcmP QcmO QbWk Qagg Qdx QcY.
End QcmQ.

Module Q4C.
Import QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

 
Lemma YivL {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbP s bo arr pl rows n bs c ->Yo s hp ->
YoV s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
Yui s bs property ->Yui t bs property.
Proof.
intros(_&_&Ix&_)H Sep Before Bound D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Bm:List.Forall2(YaR t bs)(block_rows++[YaF])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
specialize(Sep hp items Bl R).
assert(Gm:YdP t hp(YC2 bs pl rows n journal bo arr buf)items).
{ refine(Yw6 s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Yda s hp item base len(R item I)Seg).
pose proof(Sep item I base len Seg)as Apart.
unfold YU,Yc6 in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(YuE t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem YivM(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
YoV s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
YdV start s bs arr ->YdV start t bs arr.
Proof.
intros Cat H T Grow Rows Before Bound D B Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yis s t hp top world item Cache Grow Name D B _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
pose proof(Fit(Yx item)88(or_intror(or_introl(conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(YivL s t bs pl rows n bo arr c hp _ Cat H Rows Before Bound D B Keep R)].
Qed.
End Q4C.

Module QcmR.
Import QmY Qab Qae Qac.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import Qav Q3S Q5Y Qpl Qri Qfd Qn1 Qm1.
Import ListNotations.

Import QZ Q4C QPk Qwl QpN Qlz Qd6.

Import Qko QBL QZG QR0 QcGr Q3i Qbw Qcr QeJ Qxr Qbv Qa7 Qou.

 
End QcmR.

Module QcmS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL Qc8v QeW Qah Qbn9 Qm1 QaD0 QbO QU QT QJ QzS Qco Qaf QY Qol Qa5 Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import Qax.

 
Theorem YivN(start before mark:state 64 HostMemory.HostMemory)bs arr:
code before=Yi ->evaluate(Ybo,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
YdV start before bs arr ->
(forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
Ya9 start world ->
forall build mid,reached Ybo before YbN build ->
Yl build=Yl before ->evaluate(YbN,build)=(None,mid) ->
exists next,Yg3 mid world bs(n2w 88) (n2w(w2n arr-48))
(YdG(n2w(w2n arr-48))next)next/\
forall en z ret,reached Ybo before(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl mid ->
evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl mark=Yl z ->clock mark=clock z ->
exists w hp old others region tx,
region(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(n2w(w2n arr-48))next c k ->region c k) /\
Yb8 region en z/\Yl w=Yl z/\Yhz w hp region bs tx arr old others) ->
YdV start mark bs arr.
Proof.
intros M Inc Low BA Fit(_&world&q&_&Work& (Name&_) &_)Merge.
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(Yap _ _(proj1 decoder_keeps_ws)(Ybo,before)M
(eq_refl:keeps_key(strlit "ws")Ynj Ybo=true)_ _ Inc);exact Name. }
destruct(Y3P before mark M Inc)
as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world Name Work build mid Br Fb Run)as(next&Data&Finish).
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&tx&Early&Late&Keep&Fw&Top).
assert(Frame:Yb8 region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Done)as(D&_&E&_).
assert(Dom:memaddrs mark=memaddrs mid)by
exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Fz)(eq_trans D(f_equal(@memaddrs 64 HostMemory.HostMemory)Fe))).
assert(Byte:be mark=be mid)by
exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Fz)(eq_trans E(f_equal(@be 64 HostMemory.HostMemory)Fe))).
assert(Bound:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
refine(proj1(YhdG start mid mark w bs(n2w 88) (n2w(w2n arr-48))tx arr hp old others region world next arr
(N.le_refl 88)ltac:(lia)BA ltac:(lia)Work W Data _ Early Late Dom Byte Frame(eq_trans Fw(eq_sym Fz))Top)).
intros c k(_&L);unfold YU;lia.
Qed.
End QcmS.

Module QSu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL Qc8v QeW Qah Qbn9 Qm1 QaD0 QbO QU QT QJ QzS Qco Qaf QY Qol Qa5 Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import Qax.

Import QbA Qan QcmS Qcc Qko Qa7 QQ QG Qam Qwn QVs.

 
Definition YivO(s:state 64 HostMemory.HostMemory)world bs(arr:word 64)item:=
Yg3 s world bs(n2w 88) (n2w(w2n arr-48))
(YdG(n2w(w2n arr-48))item)item/\
forall p k,YdG(n2w(w2n arr-48))item p k ->
Yui s bs(fun old=>forall r,List.In r old ->
forall c n,YZ r c n ->YU p k c n).

Lemma YivP(start s:state 64 HostMemory.HostMemory)world bs arr:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
YdV start s bs arr ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
exists hp item,Yo s hp/\YbU s hp world item/\YivO s world bs arr item.
Proof.
intros Low BA Fit(hp&w&item&Ptr& (Floor&_) &Cache&Place&Gap)Name.
pose proof Cache as(W&Slot&Size&Older&Ready).
rewrite Name in W;injection W as<-.
assert(Cut:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
change(2701132496<=w2n world)in Floor.
exists hp,item;refine(conj Ptr(conj Cache(conj _ _))).
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ hp Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg;pose proof(Yda s hp item c k Ready Seg).
specialize(Gap c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros p k(Seg&High);destruct(Gap p k Seg)as[Early|[_ Rows]];[lia|exact Rows].
Qed.

Definition YivQ(start before mark:state 64 HostMemory.HostMemory)bs arr:=
forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
Ya9 start world ->
forall build mid,reached Ybo before YbN build ->
Yl build=Yl before ->evaluate(YbN,build)=(None,mid) ->
forall hp item,Yo build hp ->YbU build hp world item ->
YivO build world bs arr item ->
exists next,Yg3 mid world bs(n2w 88) (n2w(w2n arr-48))
(YdG(n2w(w2n arr-48))next)next/\
forall en z ret,reached Ybo before(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl mid ->
evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl mark=Yl z ->clock mark=clock z ->
exists w hp old others region tx,
region(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(n2w(w2n arr-48))next c k ->region c k) /\
Yb8 region en z/\Yl w=Yl z/\Yhz w hp region bs tx arr old others.

Theorem YivR(start before mark:state 64 HostMemory.HostMemory)bs arr:
code before=Yi ->evaluate(Ybo,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
YivQ start before mark bs arr ->
YdV start before bs arr ->YdV start mark bs arr.
Proof.
intros M Inc Low BA Fit Steps Cache.
refine(YivN start before mark bs arr M Inc Low BA Fit Cache _).
intros world Key Work build mid Br Fb Run.
destruct(YivP start before world bs arr Low BA Fit Cache Key)as(hp&item&H&Ready&Seed).
refine(Steps world Key Work build mid Br Fb Run hp item _ _ _).
- change(Yo(Yl build)hp);rewrite Fb;exact H.
- change(YbU(Yl build)hp world item);rewrite Fb;exact Ready.
- change(YivO(Yl build)world bs arr item);rewrite Fb;exact Seed.
Qed.
End QSu.

Module QcmT.
Import QBP Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target Ym0[]Yal=Some YcS.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst Ybf Yte.

Import HostMemory.
Import QjP QeW Qac QpR Qaa.

Local Example wrapper_lookup:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. vm_compute;reflexivity. Qed.
End QcmT.

Module Q4D.
Import QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

Import Qmt.
 
Lemma YivS {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbP s bo arr pl rows n bs c ->Yo s hp ->
w2n YG<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yui s bs property ->Yui t bs property.
Proof.
intros(_&_&Ix&_)H Before D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(YaR t bs)(block_rows++[YaF])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:YdP t hp(YC2 bs pl rows n journal bo arr buf)items).
{ refine(Yw6 s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Yda s hp item base len(R item I)Seg).
assert(Apart:YU(n2w 88)(w2n bs+80-88)base len).
{ apply(proj2(proj1 Gr item I));[unfold YC2,Ybq;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1(R item I))as Min;unfold sourceBase in Min.
apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(YuE t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Lemma YivT(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->w2n YG<=w2n bs ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YdV start s bs arr ->YdV start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yis s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[|lia].
destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtL s hp item Ready b len Seg);lia.
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YivS s t bs pl rows n bo arr c hp _ Cat H Before Dom Byte Keep Sep).
Qed.
End Q4D.

Module Q4M.
Import Qf3 QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

Import Q0i QcS QLm Qko QAv QZ Qou Qcr.

 
Lemma YivU {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbP s bo arr pl rows n bs c ->Yo s hp ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/w2n bo+72<=w2n a) ->memory t a=memory s a) ->
Yui s bs property ->Yui t bs property.
Proof.
intros(_&_&Ix&_)H Before Bound D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Bm:List.Forall2(YaR t bs)(block_rows++[YaF])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(BoR:YC2 bs pl rows n journal bo arr buf bo 72)
by(unfold YC2,Ybq,journal_output_regions,YKd;auto 12).
assert(Gm:YdP t hp(YC2 bs pl rows n journal bo arr buf)items).
{ refine(Yw6 s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Yda s hp item base len(R item I)Seg).
pose proof(proj2(proj1 Gr item I)bo 72 base len BoR Seg)as Apart.
unfold YU in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(YuE t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem YivV(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/w2n bo+72<=w2n a) ->memory t a=memory s a) ->
YdV start s bs arr ->YdV start t bs arr.
Proof.
intros Cat H T Grow Before Bound D B Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yis s t hp top world item Cache Grow Name D B _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
pose proof(Fit(Yx item)88(or_intror(or_introl(conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(YivU s t bs pl rows n bo arr c hp _ Cat H Before Bound D B Keep R)].
Qed.

Theorem YivW(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs c p r:
List.In p(invariant_sites YJ9 Yb0) ->YdLO p=true ->
YbP s bo arr pl rows n bs c ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
evaluate(p,s)=(r,t) ->YdV start s bs arr ->YdV start t bs arr.
Proof.
intros In Site Cat Before Bound Run.
assert(Member:List.In p(filter YdLO(invariant_sites YJ9 Yb0)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- &Choice).
assert(Small:off<=48)by(cbn[YdLN List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as<- <-;lia).
pose proof Cat as(_& (idx&Journal) & (hp&log&buf&items&tab&H&_) &_).
destruct Journal as(h&key&log0&hdr&tab0&_&_&_&_&_&_&_&_&Fields&_).
destruct(Yefj s t bo off name r(proj1 Fields)Run)as(G&Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YivV start s t bs pl rows n bo arr c hp hp Cat H _(N.le_refl _)Before Bound D B _ _).
- unfold Yo;now rewrite G.
- now rewrite G.
- intros a High Away;apply Word;intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Q4M.

Module Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV.
Local Abbreviation body:=(Yh guestFn_encode_receipt).
Import HostMemory.
Import Q0J Q4D Q2C QeW QtY Q4M Qan.

Example encoder_cache_key:forallb(Qah.entry_ok(strlit "ws")YekE)(functions guestAst) &&
keeps_key(strlit "ws")YekE body=true.
Proof. vm_compute;reflexivity. Qed.
End Q4N.

Module QcmU.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK Qll Qak QcX Qa0 Qip Qjr Qit QRJ Qah QagI QUp QQD QyP QvF Q4k QiK Qv9 Qcc QQw QaK QZ QbL QdN Qc5 Qa7b QVs QjP QaKt Qp4 QQf Qxr QeJ Qbr QcS.
Definition stable_push:=match find_binding(strlit "rl")Yb0 with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark YdL2 Yb0.




Import HostMemory.
Import Q1m QtY QeW Qchl Qm1 Qbh Q9u Qaa QAV Qax Qbw Qbq.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmU.

Module Q4p.
Import Qax.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QtY QPo Qmo QpR.

Import Qlz Qbb QaH Qas Qa5 Qaq QY QaO QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr.

Import QVs Qwn.

Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import QdP.

Import QZo QQw QRJ QQD Q2C QcmU.
Definition YivX p:=YdL2 p||YJ9 p.
Definition outside_copy p:=negb(YdL0 p||YdVD p).
End Q4p.

Module QcmV.
Import QFW Qak Qcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV.

Import QZo Q0J QBL QEb Qko Qbw QQw QRJ QcS QdP Qj2.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QXe QFz Qkd Qbr QagI QZo QQD Qb1h QagK QR0 QagJ QvF QOV QQf Qf0 Qb1i Qb1j QiG Qak QyI QBL.

Import HostMemory.
Import QPY Qxr Qchl QeW QXr.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmV.

Module Q0V.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QeW QYP Qah.

Import Q1Z.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).













Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=Yi ->reached YvC s q u ->YPA q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YPA outside_transaction child=true).
{ pose proof(YaT _ _(proj1 raw_push_closed)child v q u(Yfb _ _ _ _ C E)Off Next);congruence. }
unfold YvC in E;inversion E;subst;[eapply Yeq;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
End Q0V.

Module Q2Z.
Import QcL QcF.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaB QtY QPo Qmo Qam QpR Qaa.

Import QoG Qlz QgE Qbt Qcj Qbb Qdc Qaq Qbd QbA QaO Qic Qnl Qbs.
Import ListNotations.

Import Qmt QyI.

 
Inductive cache_row_read {F}(s:state 64 F)hp bs pl rows n bo arr:word 64 ->Prop:=
|cache_block a:YB bs 80 a ->cache_row_read s hp bs pl rows n bo arr a
|cache_segment log buf items tab b len a:
YdP s hp(YC2 bs pl rows n log bo arr buf)items ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
List.In tab items ->YZ tab b len ->YB b len a ->
cache_row_read s hp bs pl rows n bo arr a.



Lemma YivY {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbP s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,cache_row_read s hp bs pl rows n bo arr a ->memory t a=memory s a) ->
Yui s bs property ->Yui t bs property.
Proof.
intros(_&_&Ix&_)H D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(YaR t bs)(block_rows++[YaF])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a R;apply Keep;now apply cache_block]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:YdP t hp(YC2 bs pl rows n journal bo arr buf)items).
{ refine(Yw6 s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
apply Keep;exact(cache_segment s hp bs pl rows n bo arr journal buf items item base len a Gr Bl I Seg(conj Left Right)). }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(YuE t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
End Q2Z.

Module QEf.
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
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QeW QYP Qah.

Import Q1Z.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q0V Q2Z Qaq Qas QeW QcL QyI.
Definition YivZ(s:S)hp bs pl rows n bo arr a:=
cache_row_read s hp bs pl rows n bo arr a \/w2n a+8<=w2n bs \/
exists world item b len,YbU s hp world item/\YZ item b len/\
w2n arr+128<=w2n b/\YB b len a.

Definition Yiva(start caller:S)bo arr pl rows n bs:=
forall s,caller_path YsK(Seq Ysw Yhra)s(YekF false)caller ->
exists c raw stable read hp,YhrS s bo arr pl rows n bs c raw stable read/\
Yo s hp/\YdV start s bs arr/\
forall a,YivZ s hp bs pl rows n bo arr a ->read a.
End QEf.

Module Q2J.
Import Qax.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QtY QPo Qmo QpR.

Import Qlz Qbb QaH Qas Qa5 Qaq QY QaO QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr.

Import QVs Qwn.

Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import QdP.

Import QZo QQw QRJ QQD Q2C QcmU.

Import QXr QcmV Q4p QQf QBL QXe.
Definition before_leaf p:=YdVb p||YivX p.

Import QW5 QB4 Qchl QM2 QEf Q0V QZS QOT.
Definition Yivb f:=receipt_callee f&&negb(bool_decide(f=strlit "lst_push")).
Definition Yivc p:=negb(before_leaf p) ||YJ9 p.
Fixpoint before_loop_check(p:prog 64):bool:=
if YsK p then true else
negb(before_leaf p) &&
match p with
|Seq a b=>YeR before_leaf Yivb a&&
forallb Yivc(invariant_sites before_leaf a) &&before_loop_check b
|Dec _ _ _ b=>before_loop_check b
|DecCall _ _ f _ b=>Yivb f&&before_loop_check b
|_=>false end.

Example checked_loop_prefix:before_loop_check Yb0=true/\
replace_spine YsK(Seq Ysw Yz7)(YekF false)=Some Yb0.
Proof. vm_compute;split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition Yivd(start caller:S)bo arr pl rows n bs:=
forall s,caller_path YsK(Seq Ysw Yhra)s(YekF false)caller ->
YdV start s bs arr ->
exists c raw stable read hp,QDu.YhrS s bo arr pl rows n bs c raw stable read/\
Yo s hp/\forall a,YivZ s hp bs pl rows n bo arr a ->read a.
End Q2J.

Module QcmW.
Import Qax.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QtY QPo Qmo QpR.

Import Qlz Qbb QaH Qas Qa5 Qaq QY QaO QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr.

Import QVs Qwn.

Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import QdP.

Import QZo QQw QRJ QQD Q2C QcmU.

Import QXr QcmV Q4p QQf QBL QXe Q2J.


Definition tail_sites b:=invariant_sites YJ9(YhrW b).
End QcmW.

Module QcmX.
Import Qao.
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
Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Import HostMemory.
Import QagO Q2C QeW QtY QagM Qou QdS Qcr Qcc QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qchl QcmB Qb1i Qko Qbw Qbq QAv.


Import QcmC QcmD QcmE QaeI Qeu Qag.

Import SourceSemantics.
Import QcmF QcmG Qa7 QG.

Import QcmJ Qai Qay QaN QcmP QcmO QbWk Qagg Qdx QcY.

Import QcmQ QY Qaz QaC.
 
End QcmX.

Module QcmY.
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

Import QxN Qpp Qam QOG Qhk QaY QaN Qdi Qbi Qb0 QQ Qfr Qav Qae Qad QZ Qaj Qa7 Qag Qab Qaa Qau Qcc Qdf Qic QbC QaS QaM.

Local Example setup_route:unique_route[seq_second;seq_second]YIh Ywl YkH.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example keys_ok:
forallb(fun k=>forallb(Qah.entry_ok k Yhh)(functions guestAst) &&
keeps_key k Yhh YkH)
[strlit "bal_accounts";YbA;Yag true;Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma Yive {F}(start en:state 64 F):
mapped start ->reached QG.entry_call start Yal en ->
exists s b,reached QG.entry_call start Ywl s/\
evaluate(YO0,s)=(None,b) /\reached YkH b Yal en.
Proof.
intros M At.
destruct(YJu start en M At)as(init&head&ordinal&ls&val&last&Seen&ToEn&_).
destruct(YMP start init M Seen)as(call&Root&ToInit).
destruct(YeF _ _ _ _ start call setup_route(proj1 M)Root)as(s&Visit&Path).
exists s,call;split;[exact Visit|split].
- rewrite bal_site_shape in Path.
cbn[QaY.follows_route descend]in Path.
destruct Path as(p&u&Eq&First&Rest);injection Eq as<-.
cbn[QaY.follows_route descend]in Rest.
destruct Rest as(q&v&Eq&Second&_& ->);injection Eq as<-.
inversion First;subst;inversion Second;subst.
match goal with H:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end;assumption.
- exact(Yn _ _ _ _ _ _(YdO _ _ _ _ _ ToInit)ToEn).
Qed.
Lemma Yivf {F}(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists b floor,YTc b floor/\reached YkH b Yal en/\code b=Yi.
Proof.
intros M Base U P R Time.
destruct(Yive start en M R)as(s&b&Visit&Run&To).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as T.
pose proof(Ycv7 start s lower M Base U P Visit
ltac:(pose proof(YaE _ _ _ _ To);lia))as A.
pose proof A as(h&fp&sp& (H&_) &_&Hi&_).
exists b,(w2n h);refine(conj _(conj To(proj1(YQ _ _ _ _ Run Ms)))).
exact(proj1(Ycyg s b(w2n h)Ms A(ex_intro _ h(conj H(conj(N.le_refl _)Hi)))Run)).
Qed.

Definition Yivg:=[strlit "bal_accounts";YbA;Yag true;Yag false].
Lemma YWG {F}(s t:state 64 F)p:
code s=Yi ->reached YkH s p t ->
forall key,List.In key Yivg ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C To key I.
pose proof keys_ok as K;apply forallb_forall with(x:=key)in K;[|exact I].
apply andb_true_iff in K;exact(proj2(Yak _ _(proj1 K)_ _ _ _ C(proj2 K)To)).
Qed.

Lemma Yivh {F}(start en:state 64 F)lower p(t:state 64 F)dir buf:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
reached Yal en p t ->
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n dir<=w2n buf/\
(forall ix,FLOOKUP(globals en)(Yag true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf) /\
forall key,List.In key Yivg ->FLOOKUP(globals t)key=FLOOKUP(globals en)key.
Proof.
intros M B U P R Time To Name Key.
destruct(Yivf start en lower M B U P R Time)
as(b&floor& (tab&key&hp&_&_&_&_&Buf&Init) &Path&Code).
cbn[initialized_builder_tables YvL builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
pose proof(YWG _ _ _ Code Path)as Keep.
rewrite(Keep _(or_introl eq_refl))in Name.
rewrite(Keep _(or_intror(or_introl eq_refl)))in Key.
change(FLOOKUP(globals b)YbA=Some(ValWord key))in Buf.
change(FLOOKUP(globals b)(Yag true)=Some(ValWord stor))in Stor.
rewrite Name in Tab;injection Tab as<-;rewrite Key in Buf;injection Buf as<-.
split;[lia|split].
- intros ix Ix;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))))in Ix.
rewrite Ix in Stor;injection Stor as<-;lia.
- intros k I;rewrite(Keep k I);exact(YWG _ _ _ Code(Yn _ _ _ _ _ _ Path To)k I).
Qed.
End QcmY.

Module Q20.
Import Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QaA QbA QcM QHB QbR QeG Qar QA0 QY QT Qah QcN QbG QZ Qbo9 QQ Qc8d Qaf QJ Q2Y Q4b QBh Qjz QN Qaq Qas QG Qc4k Qaz Qvo Qy6 QvW QtW QsX QaD0 Qee Q3c QRV QK1 Qpq QOS QOw Qdr Q9V Qab QdV QchH QT4 Qc8t.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Q6f Qc8M Qpf Qpv QrJ QzK Qy4 Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q2i Qc8e Qvw Qa5 Q4b.

Import Q2r QK1 QchC QchD QaA Qae Qx5 Qc3r QxF Qkj.


 
Definition Yx9 {F}(s:state 64 F)hp tab rows R X(packet p:word 64)len:=
YnM s hp tab rows R X p len \/(p=packet/\len=96).

Lemma Yivi {F} X(origin s:state 64 F)hp rows R out tab:
Yfd X origin s hp rows R out ->Yjg s hp tab rows R X ->
forall p len,Yx9 s hp tab rows R X out p len ->
88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros G A p len[P|(-> & ->)];[exact(Y8e X origin s hp rows R out tab G A p len P)|].
destruct G as((_&Sep&_) & (Below&_&_&_&Out&_)).
destruct(Below out 96 Out)as(B1&B2&B3);do 3(split;[lia|]).
intros c k I;exact(proj1(proj2(proj2(proj2(Sep c k I))))out 96 Out).
Qed.

Lemma Yivj {F} X(s:state 64 F)hp rows R out tab(sys:state 64 HostMemory.HostMemory)bs tx arr:
Yjg s hp tab rows R X ->
YYG sys bs tx arr(Yx9 s hp tab rows R X out) ->YYG sys bs tx arr(YnM s hp tab rows R X).
Proof.
intros A(C1&_& (w&q&Live&C3) &C4).
split;[intros c l J;exact(C1 c l(or_introl J))|split;[|split]].
- destruct(YJO _ _ _ _ _(proj2(proj2 A)))as(ks&ns&ord&half&AT).
exists ns,((2*half+1)*32);split.
+right;exact(YVx _ _ _ _ _ _ _ _ _ _ _ AT(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+destruct AT as[(_&_&_&Min&_)|(pos&next&_&_&_&_&Min&_)];lia.
- exists w,q;split;[exact Live|intros b k c l Seg J;exact(C3 b k c l Seg(or_introl J))].
- intros u Q h old Rows Ready r I b k c l Seg J;exact(C4 u Q h old Rows Ready r I b k c l Seg(or_introl J)).
Qed.

Theorem Yivk(last origin z sys:S)bs arr tx packet hp dir registry regions X ws pl msg item
h0 previous prior oldOwn oldTx world:
Yfd X origin last hp registry regions packet ->
Yjg last hp dir registry regions X ->
Yg3 last ws bs pl msg X item ->
X(n2w 88)(w2n arr+128-88) ->w2n bs+80<=w2n arr+128 ->88<=w2n bs ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
Yhz z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,YnM last hp dir registry regions X b k ->oldOwn b k) ->
YaC sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
YYG sys bs tx arr(Yx9 last hp dir registry regions X packet).
Proof.
intros Group0 Accounts Data Prefix Order Low Floor Age Upper Top Packet Inc0 Live Write.
assert(Inc:forall c len,Yx9 last hp dir registry regions X packet c len ->oldOwn c len)
by(intros c len[J|(-> & ->)];[exact(Inc0 c len J)|exact Packet]).
assert(Span:forall c len,Yx9 last hp dir registry regions X packet c len ->
w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(Yivi X origin last hp registry regions packet dir Group0 Accounts c len Part)as(A&B&C&Away).
specialize(Away _ _ Prefix);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia. }
split;[exact Span|split].
- destruct(YJO _ _ _ _ _(proj2(proj2 Accounts)))as(ks&ns&ord&half&AT).
exists ns,((2*half+1)*32);split.
+left;right;exact(YVx _ _ _ _ _ _ _ _ _ _ _ AT(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+destruct AT as[(_&_&_&Min&_)|(pos&next&_&_&_&_&Min&_)];lia.
- split.
+exists world,item;split;[exact Live|].
intros b k c len Seg Part;destruct Data as(_&_&_&_&_&_&Loc&High).
destruct(Loc b k Seg)as[(_&End)|Late].
*left;specialize(Span c len Part);lia.
*exact(proj2(proj2(proj2(Yivi X origin last hp registry regions packet dir Group0 Accounts c len Part)))b k(High b k(conj Seg Late))).
+intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yj sys bs i=Yj z bs i).
{ intros i Bound;unfold Yj;apply Write.
- rewrite Yq by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->YaB z h0 q ->Yb8(YZ q)z sys).
{ intros q In R p width a Piece0 Cell.
pose proof(proj2(Yda z h0 q p width R Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YB in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia. }
pose proof(YiQ8 z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
*destruct(Y6z z build bs tx h0 previous Rows Ready
(Yci z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)
as(q&Q&Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
*right;specialize(Span c len Part);lia.
Qed.

Theorem Yivl(sys:S)bs arr buf item world txNow:
YaC sys world item ->Yo sys txNow ->w2n bs+80<=w2n arr+128 ->
YhcJ sys bs arr buf item ->
exists last hp dir origin packet registry regions records zones X,
Yiqa sys bs arr item last hp dir origin packet registry regions records zones X/\
Yiqc last sys hp dir packet bs arr buf records zones X/\
YYG sys bs txNow arr(Yx9 last hp dir registry regions X packet).
Proof.
intros Live Current FrontNow(initial&last&en&z&finish&ret&pl&rows&n&bo&tx&log&cell&dir&floor&packet&stop&msg&fence&first&hp0&outer&sources&X&ws0&h&Facts).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
cbv zeta in Facts.
destruct Facts as(M&At&E&Run&Loop&W&Data&R&D&St&Peer&Protected&Rows&FieldsE&Room&Size&Order&Front&Low&Before&Fit&K&L&T&Floor&Pair&Late&Empty&S0&Ptr&IxFinish&StoreLayout&Header&SameFinish&Key&Grow&High&Dom&Byte&Mark).
pose proof Loop as((Runtime&hp&parts&records&zones&old&fresh&index&A&Directory&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_).
pose proof(Y5k last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp1&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yd6 en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yd6(Yl en)bw);now rewrite E. }
assert(Ac:Yjg en hp dir registry regions X)by(change(Yjg(Yl en)hp dir registry regions X);now rewrite E).
pose proof(proj1 En)as(Reg&_).
pose proof(YiqQ X origin en hp registry regions packet dir bs tx msg fence first owns
(Yqt X origin last en hp registry regions packet E Group)Ac Reg
(proj2(proj2(proj2(proj2(Yzm last en bs tx buf arr msg owns X E W))))))as Scan.
assert(Away:forall r,List.In r sources ->Yau r=32 ->Yav(YnM en hp dir registry regions X)r).
{ intros r I Width c k p len PrivatePart Part.
change(YnM(Yl en)hp dir registry regions X c k)in PrivatePart;rewrite E in PrivatePart.
destruct(Y8e X origin last hp registry regions packet dir Group Accounts c k PrivatePart)as(_&_&_&Apart).
pose proof(Apart p len(proj2(R r I Width)p len Part));unfold YU in*;tauto. }
destruct(Yhbs initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YnM en hp dir registry regions X)
Room M At(proj1 En) (Yzm last en bs tx buf arr msg owns X E W)
(YhVg last en bs tx sources E St)(YVE last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(YpE last en bs _ E Rows)FieldsE
(YLQ last en tx hp0 outer sources D(YDj last last en tx E(YTT last tx))Ts)
(YSt last en hp0 sources X E R)Floor Pair EmptyEn Run
Scan Away)as(_& (region&Inc&Keep&_) &_&_&_& (_&Catalog) &Carry&_).
assert(Kept:Yb8(YnM en hp dir registry regions X)en z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
assert(Final:Y4H last sys dir).
{ destruct Catalog as(top&ps&rs&zs&os1&fs1&ix&Pt&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gap&_).
unfold Yo in Pt;rewrite Ptr in Pt;injection Pt as<-.
assert(Pfinish:Yo finish txNow).
{ change(Yo(Yl sys)txNow)in Current;now rewrite S0 in Current. }
assert(G:w2n h<=w2n txNow)by exact(High txNow Pfinish).
intros area Resident.
apply(Yhaw finish sys dir S0 area).
refine(Yhax z finish h txNow dir ps rs zs Cat
(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))Dom Byte Pfinish G _ _ area
(Carry area(Yhaw last en dir E area Resident))).
- rewrite Key;exact(eq_sym(proj1(proj2 Cat))).
- intros p n0 P a0 C;apply Mark.
+pose proof(Ync z h dir ps rs zs Cat p n0 P)as(_&_&U);unfold YB in C;lia.
+specialize(Gap p n0 P);unfold YU in Gap;unfold YB in C;intros ->.
rewrite Yq in C by(pose proof(w2n_lt stop);lia);lia. }
change(Yb8(YnM(Yl en)hp dir registry regions X)en z)in Kept.
rewrite E in Kept.
destruct(Grow hp A)as(Dir&Bound).
exists last,hp,dir,origin,packet,registry,regions,records,zones,X.
split.
2:{ split.
{ assert(IxOrigin:YLj last sys)by
exact(YCo last finish sys IxFinish(YFQ finish sys S0)).
pose proof(YhcB last finish sys SameFinish(YhcH finish sys S0))as Same.
exists pl,rows,n,bo,tx,log,cell,floor,stop,msg,fence,first,parts.
refine(conj Loop(conj W(conj Directory(conj Protected(conj Final(conj IxOrigin(conj StoreLayout(conj Header(conj Same(conj Named _)))))))))).
intros bound HBound Cache.
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ&_&ByteZ&_).
pose proof Reg as(_&_&_&_&_&_&_&_&Tx&Fence&_).
refine(YiqZ initial en z sys ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item
Room M At(proj1 En) (Yzm last en bs tx buf arr msg owns X E W)
(YhVg last en bs tx sources E St)(YVE last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(YpE last en bs _ E Rows)FieldsE
(YLQ last en tx hp0 outer sources D(YDj last last en tx E(YTT last tx))Ts)
(YSt last en hp0 sources X E R)Floor Pair EmptyEn Run
(YLP last en bs tx buf arr E Protected)
(Yh5h last en msg E Header) (proj1(proj2 En))Size Late FrontNow ltac:(lia)
Ptr _ _ _ _ Cache Live _).
- apply High;change(Yo(Yl sys)bound)in HBound;now rewrite S0 in HBound.
- change(memaddrs(Yl sys)=memaddrs en);rewrite S0;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ.
- change(be(Yl sys)=be en);rewrite S0;change(be finish=be en);now rewrite Byte,ByteZ.
- rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals last);exact(proj1 Same).
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
destruct(Yhd5 initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YnM en hp dir registry regions X)
Room M At(proj1 En) (Yzm last en bs tx buf arr msg owns X E W)
(YhVg last en bs tx sources E St)(YVE last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(YpE last en bs _ E Rows)FieldsE
(YLQ last en tx hp0 outer sources D(YDj last last en tx E(YTT last tx))Ts)
(YSt last en hp0 sources X E R)Floor Pair EmptyEn Run Scan Away Size Late)
as(top&previous&prior&oldOwn&Top&_&Packet&More&_).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yo in H,Ptr;rewrite Ptr in H;now injection H);subst top.
pose proof Reg as(_&_&_&_&_&_&_&_&Tx&Fence&_).
refine(Yivk last origin z sys bs arr txNow packet hp dir registry regions X ws0 pl msg item h previous prior oldOwn tx world
Group Accounts Data(proj1(proj2(proj2 W)))FrontNow Low ltac:(lia)Bound _ Top Packet _ Live _).
- apply High;change(Yo(Yl sys)txNow)in Current;now rewrite S0 in Current.
- intros b k J;apply More;change(YnM(Yl en)hp dir registry regions X b k);now rewrite E.
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
exists ws0,pl,msg.
refine(conj Group(conj Accounts(conj Private(conj Data(conj(proj1(proj2(proj2 W)))_))))).
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ&_&ByteZ&_).
split;[change(FLOOKUP(globals(Yl sys))(strlit "bal_accounts")=Some(ValWord dir));now rewrite S0|].
split;[change(Yhc5(Yl sys)bs hp);now rewrite S0|].
split.
- intros top H;apply(N.le_trans _ _ _ Bound);apply High;change(Yo(Yl sys)top)in H;now rewrite S0 in H.
- split;[change(memaddrs(Yl sys)=memaddrs(Yl last));rewrite S0,<-E;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ|].
split;[change(be(Yl sys)=be(Yl last));rewrite S0,<-E;change(be finish=be en);now rewrite Byte,ByteZ|].
exact(YiqU X origin last en z finish sys hp registry regions packet dir h Group Accounts E Kept S0 Bound Mark).
Qed.
End Q20.

Module QcmZ.
Import Base.
Import words.
Import panSem.
Import QM9 Qb7h Qbz QaR QY Qas Qbt Qb9 Qcj Qbs QaQ QaW Qaz Qbb Qaq Qad QaH Qbd Qee QCn QBh Qb7Z Q8l QEJ Qjz.
Open Scope N_scope.

Import finite_map.
Import QaI QSA Qy6 QO3 QbR QzK Qa5 QNG Qb7g.


Import QBg Qdr Qsl QeH QLV QR8 QIP QkX.

 
Lemma Yivm {F}(s t:state 64 F)bs tx h:
account_snapshot s t bs tx ->w2n h<=w2n tx ->account_snapshot s t bs h.
Proof.
intros(S&Mark)L;split;[exact S|].
intros X Old hp r R Name b len Seg Early.
refine(Mark(fun c k=>w2n c<w2n h ->X c k)_ hp r R Name b len Seg ltac:(lia)Early).
intros top q Ready Field c k Piece _ H;exact(Old top q Ready Field c k Piece H).
Qed.

Definition Yivn(s:state 64 HostMemory.HostMemory)bs arr buf:=
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s h ix ->target_clear s bs h arr ix/\w2n arr+128<=w2n(Yx ix) /\
Yav(fun b len=>b=buf/\len=64)ix.

Lemma Yivo(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YbY t tx ->Yivn s bs arr buf ->
Yro s t ->(forall h,Yo s h ->w2n h<=w2n tx) ->
account_snapshot s t bs tx ->Yj8 t bs tx buf arr.
Proof.
intros(_&top&ps&rs&zs&os&fs&index&Top&_&Bl&_&Group&Fresh&_)
Fields Archive Origin Limit Snap hp old fresh ix Ptr Block Tr Members Name Ready.
destruct(Origin hp ix Ptr Name Ready)as(h&H&N&R).
destruct(Archive h ix H N R)as((Bounds&_&_&Old) &Low&Gap).
specialize(Limit h H).
refine(conj Low(conj _ Gap)).
intros b k c len J Seg;destruct(Bounds c len Seg)as(B&_&U).
destruct J as[(-> & ->)|[(-> & ->)|(r&I&Part)]].
- pose proof(Yre t hp ix c len(YaQ t hp ix Ready)Seg).
left;change(w2n(n2w 88:word 64))with 88;lia.
- right;lia.
- destruct(in_app_or _ _ _ I)as[A|A].
+assert(E:old=os).
{ apply(Yx7 t bs _ hp top old os Block Bl).
- intros q K;exact(Members q(in_or_app _ _ _(or_introl K))).
- intros q K;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl K)))). }
subst old.
exact(Old t(Yivm s t bs tx h Snap Limit)top os Bl
(fun q K=>Fresh q(in_or_app _ _ _(or_introl K))(or_introl K))r A b k c len Part Seg).
+destruct(YhTC _ _ _ _ Tr A)as(spec&J& (_&Field) &_).
pose proof(Fields spec _ J Field).
pose proof(Yre t hp r b k(Members r I)Part).
right;lia.
Qed.
End QcmZ.

Module QOY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Import alignment.
Import QgK Qdc.
Import QarS Q65 ProtectedGlobal Qdd Qasj QMJ QaO.
Import QGN Qaty QbR Qac QyQ Qe9 QauA Qhv QkI QqK QnQ Qdf QWG Qh5.

 
Definition Yivp(b:word 64)(n:N):=True.
Definition Yivq(a:word 64):=a=(n2w 88:word 64).
Definition Yivr(X:word 64->N->Prop):YAi:=fun _ _ b n=>X b n.
Lemma YQ0 X r:
Yt2 Yivp Yivq(Yivr X)r ->Yav X r.
Proof.
intros Sep b n c k In Seg;destruct(Sep c k Seg)as(_&_&Zone).
exact(Zone _ BalanceList b n eq_refl In).
Qed.
Definition Yivs {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F):=
forall b n a,X b n ->YB b n a ->memory s a=m0 a.
Definition YsL {F}(X:word 64->N->Prop)m0(s:state 64 F)bs pl rows n bo arr tx log buf:=
Yivs X m0 s/\(forall b k,X b k ->YU b k buf 64) /\
YqD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf Yivp Yivq(Yivr X) /\
exists hp,Yo s hp/\(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) /\
Ylr s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Yivp Yivq(Yivr X).

 
Theorem Yivt {F}X m0(s t:state 64 F)p buf bs pl rows n bo arr tx log:
YBB p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->YsL X m0 s bs pl rows n bo arr tx log buf ->
YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros Piece M K Low Hi Group Run(Words&Away&Index&hp&H&Fits&Snap).
destruct(YLk s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
split;[|split;[exact Away|split;[exact(YeDm s t p buf bs pl rows n bo arr tx log _ _ _ Piece M K Low Hi Group Index Run)|]]].
- intros b k a In Cell;rewrite Around;[exact(Words b k a In Cell)|].
pose proof(Away b k In);unfold YU,YB in*;lia.
- pose proof Group as(front&xs&ys&Ph&_&_&_&TxFit&_).
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr(BuilderKeyBuffer buf)tx buf eq_refl Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists hp;split;[unfold Yo;rewrite Same;exact H|split;[exact Fits|]].
refine(proj1(YeDh s t hp hp bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(Y2J hp _ _ _)
(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _)).
+split;[exact D|intros a Cell;apply Around;unfold YB in Cell;lia].
+split;[exact D|intros a Cell;apply Around;unfold YB in Cell;lia].
+intros old fresh B T Gr q b len a In Seg Cell;apply Around.
pose proof(proj2(proj1 Gr q In)_ _ _ _ Region Seg);unfold YU in*;unfold YB in Cell;lia.
Qed.
End QOY.

Module Q0A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import SourceSemantics.
Import Qar QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QgK Qdc QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qdy QfQ Qao Qcv Qcq Qcs Qav QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi QkX QW1 QlC QcU Qasp Qasr Qbj QlS Qbh Qbi Qass Qau6 Qau7 Qau8 Qes QiY QMm Qih Qau9 QGN Qaty Qje QdV Qdf QnQ QA2 Qhv QqK QkI QYV QS1 Qb2 Qgm QiM Qeb QDi QJc Qsm Qno Qau0 Qau4 Qkp QaV Qgo Qai QfD Qg5 QgX QaN QcG Qe0 Qfh Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qaj QcT Qey QbQ Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qau Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qca QeR Qf3 QaC Qdz QfL QhZ Qkc QcB Qcw Qj0 QBV QXT QnR QX5 Qsr Qd7 QRp QYp QX6 QeG Qaue Qauf Qaug Qauh Qem Q65 Qdd Qh5 Qaui Qsd Qauj Qauk QWG Qatq QauC Qgg Qf7 Qcj QiL QauA Qe9 QOY.
Open Scope N_scope.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).

Lemma Yivu {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf:
Yl t=Yl s ->YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof. intros E R;change(YsL X m0(Yl t)bs pl rows n bo arr tx log buf);rewrite E;exact R. Qed.
Lemma Yivv(X:word 64->N->Prop)r(owns:word 64->N->Prop)k:
40<=k ->owns(n2w 88)k ->Yav owns r ->Yav X r ->Yt2 Yivp Yivq(Yivr X)r.
Proof.
intros Wide Own Away Beside b len Seg;split;[exists b,len;split;[exact Logic.I|lia]|split].
- intros ad ->;pose proof(Away _ _ b len Own Seg);unfold YU in*;lia.
- intros ad kind p m _ In;exact(Beside p m b len In Seg).
Qed.

 
Theorem Yivw {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf(in_block:bool)row tab key value ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in 88<=w2n bs ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros owns Low G Member Slot M T K V Fit Query Run(Words&Away&Index&hp&H&Fits&Snap).
destruct Snap as(os&fs&B&Y&Group&Sep).
destruct(YeBp s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret X G Member Slot M T K V Fit)
as(top&old&fresh&P&_&_&Bl&Tx&New&Grow&Keep&_).
- intros h xs ys X1 Y1 Gr a Q;destruct(Query h xs ys X1 Y1 Gr a Q)as(b&len&In&C);exists b,len;split;[tauto|exact C].
- intros h Ph b len In;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Fits b len In).
- intros h xs ys _ X1 Y1 Gr q In.
destruct(YpQ s hp h bs tx _ _ os fs xs ys _ _ B Y Group X1 Y1 Gr)as(<- & <-).
exact(YQ0 X q(Sep q In)).
- exact Run.
- split;[|split;[exact Away|split]].
+intros b len a In C;rewrite(Keep b len a(or_intror In)C);exact(Words b len a In C).
+exact(YeDp s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret buf Yivp Yivp Yivq(Yivr X)
G Member Slot M T K V Fit Query Index(fun _ _ I=>I)Run).
+exists top;split;[exact P|split;[intros b len In;pose proof(Fits b len In);pose proof(Grow hp H);lia|]].
exists old,fresh;split;[exact Bl|split;[exact Tx|split]].
*split;[|exact(proj2 New)];intros q In;destruct(proj1 New q In)as(Rd&Ap);split;[exact Rd|intros b len c k O Sg;exact(Ap b len c k(or_introl O)Sg)].
*intros q In;pose proof(proj2(proj1 New q In))as Ap.
apply(Yivv X q owns(w2n bs+80-88));[lia|left;unfold Ybq;auto 12| |];intros b len c k O Sg;[exact(Ap b len c k(or_introl O)Sg)|exact(Ap b len c k(or_intror O)Sg)].
Qed.

 
Theorem Yivx {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf addr ret:
let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
Ywh s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M G Addr Fit Query Run Beside.
pose proof Beside as(_&_&_&hp&Hp&_).
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yo in H;rewrite Hp in H;injection H as<-.
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:Ywh en bs pl rows n bo arr tx log builder addr 20)
by(change(Ywh(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(Cover:forall h xs ys,List.Forall2(YaR en bs)(block_rows++[YaF])xs ->
List.Forall2(YaR en tx)tx_rows ys ->YdP en h(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,Ycy addr(record_key_size row)x ->exists b len,
(Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yx q<>Yx item/\YZ q b len) /\YB b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:YdP en hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(YdP(Yl en)hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaR en bs)(block_rows++[YaF])old)
by(change(List.Forall2(YaR(Yl en)bs)(block_rows++[YaF])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaR en tx)tx_rows fresh)
by(change(List.Forall2(YaR(Yl en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(YpQ en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
apply(Yivu X m0 fin t);[exact Exit|].
exact(Yivw X m0 en fin bs pl rows n bo arr tx log buf true row(Yx item)addr(n2w 1)rv Low Ge Member Se Me T K V Fit Cover Body
(Yivu X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.

 
Theorem Yivy X m0 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YsL X m0 en bs pl rows n bo arr tx log buf ->YsL X m0 last bs pl rows n bo arr tx log buf.
Proof.
intros D start At Nib Nlo U P G Floor High Run Time(Words&Away&Index&hp&Hp&Fits&Snap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(front&_&_&Ph&_&Hi&BsFit&TxFit&_).
unfold Yo in Ph;rewrite Hp in Ph;injection Ph as<-.
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Old:forall x,w2n nib+64<=w2n x ->w2n YG<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L L' H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|split;[exact Away|split;[exact(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf _ _ _ D At Nib Nlo U P G Index Floor Run Time)|]]].
- intros b len a In Cell;pose proof(High b len In);pose proof(Fits b len In);unfold YB in Cell.
rewrite Old;[exact(Words b len a In Cell)|lia|lia|lia].
- exists next;split;[exact H|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(YeDh en last hp next bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(Y2J hp _ _ _)
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+split;[exact Dom|intros a Cell;unfold YB in Cell;apply Old;lia].
+split;[exact Dom|intros a Cell;unfold YB in Cell;apply Old;lia].
+intros old fresh B T Gr q b len a In Seg Cell.
destruct(proj1 Gr q In)as(Ready&Ap);pose proof(Yda en hp q b len Ready Seg)as Sp.
destruct Ready as(Base&Wd&Wide&Content);pose proof(Yha en hp _ _ _ _ Content Base Wide b len Seg)as Sz.
pose proof(Ap(n2w 88)(w2n bs+80-88)b len ltac:(left;unfold Ybq;auto 12)Seg)as Aw.
unfold YU in Aw;change(w2n(n2w 88:word 64))with 88 in Aw;unfold YB in Cell;apply Old;lia.
Qed.

 
Theorem Yivz {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YgP s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YaZ s bs pl rows n bo arr tx log region ->
evaluate(YgP,s)=(Some(panSem.Return rv),t) ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros region M Base Root Low Before Hi Align KB Group Run(Words0&Gap&Index&hp&Hp&Fits&Snapshot).
destruct Group as(h&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(Index hp old fresh Hp B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(pinned:=YL8 bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/X b len).
assert(Sep:Yav(Yum owns buf)r).
{ intros b k c len[[O|Piece]|O]Seg.
- exact(Apart b k c len O Seg).
- exact(YQ0 X r SeparatedRanges b k c len Piece Seg).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,Yum owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(Yha s hp _ _ _ _ Content L Wide b k Seg).
- exact(Fits b k Piece).
- unfold sourceBase in Low;lia. }
destruct(YeDf initial s t hp r buf rv owns M Base Root Hp A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)
as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x[Bcell|[Tcell|(q&b&k&In&Seg&Cell)]].
- apply(Words(n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold YB in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold YB in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:Ydi(Ybq bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold Ybq,region;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YU in*;unfold YB in Cell;lia. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Words b len a(or_intror In)Cell);[exact(Words0 b len a In Cell)|].
pose proof(Gap b len In);unfold YU,YB in*;lia.
- intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeDM s t bs tx hp top _ old fresh xs ys ltac:(lia)TL(proj1 Span)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(YdA r arrays);split.
{ rewrite(Yap _ _(proj1 fill_preserves_builder_index)(YgP,s)(YP _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Global. }
split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
+intros b len c k O Seg;exact(Away b len c k(or_intror O)Seg).
+apply(Yivv X _ pinned(w2n bs+80-88));[unfold sourceBase in Low;lia|left;split;reflexivity| |].
*intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
*intros b len c k O Seg;exact(Away b len c k(or_introl(or_intror O))Seg).
- exists top;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(YeDh s t hp top bs pl rows n bo arr tx log region _ _ _ _ _ _ Snapshot(Y2J hp _ _ _)
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _)).
+split;[exact D|intros a C;apply Keep;left;exact C].
+split;[exact D|intros a C;apply Keep;right;left;exact C].
+intros xs ys X1 Y1 All q b len a In Seg Cell.
destruct(YpQ s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto.
Qed.
End Q0A.

Module Q07.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import SourceSemantics.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QgK Qdc QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qdy QfQ Qao Qcv Qcq Qcs Qav QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag QbO QEt QGN Qaty Qkk QbR QUr Qar QauS Qem Qaud Qhv Qdf QkI Qauc QauG QauM QauR Q0Y QatC QatD QJc QS1 Qeb QbQ QcC QeT Qfj Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt QfB Qbo QaB Qfl Qaw QvH Qno Qb2 Qve Qfk QaY QiB Qcw QzI Qdn QeK Qbf Qam Q0d QLu Qbg QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Q5k QgG Q8e Qaz Qatx Qatz Qau1 QAI QqK Qkp Qsk QnQ Qfd Qau5 QaV Qgo Qai QfD Qg5 QgX QaN QcG Qe0 Qfh QcU Qdu Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx Qa7 Qaj QcT Qey Qd2 Qbl QdS Qek Qau Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QaC QfL QhZ Qgm QiM Qau4 QRp Q65 Qdd Qasj Qkc QcB Qj0 QauT Qaso Qxb QLb Qyw QaI Qars Qaqi QkX QW1 QlC Qasp Qasr Qbj QlS Qbh Qbi Qass Qau6 Qau7 Qau8 QiY QMm Qih Qau9 Qje QdV QA2 QYV QDi Qsm Qau0 QBV QXT QnR QX5 Qsr Qd7 QYp QX6 QeG Qaue Qauf Qaug Qauh Qh5 Qaui Qsd Qauj Qauk QWG Qatq QauC Qgg Qf7 Qcj QiL QauA Qe9 QOY QZC Qu3 QauD QauB QauU Qau3 QapG Q0A.
Open Scope N_scope.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation getcode:=(Yh guestFn_get_code).

 
Theorem Yiw0 {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->(forall b k,X b k ->YU b k buf 52) ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer kb) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
YsL X m0 s bs pl rows n bo arr tx log kb ->YsL X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf Lo End Early Apart G Gl Dom Byte W(Words&Away&Index&hp&Hp&Fits&Snap).
pose proof G as(front&_&_&Ph&_&_&_&TxFit&_).
unfold Yo in Ph;rewrite Hp in Ph;injection Ph as<-.
split;[|split;[exact Away|split;[exact(YeDk s t bs pl rows n bo arr tx log(BuilderKeyBuffer kb)kb _ _ _ Lo End Early G Index Gl Dom Byte W)|]]].
- intros b k a In Cell;rewrite W;[exact(Words b k a In Cell)|].
pose proof(Apart b k In);unfold YU,YB in*;lia.
- exists hp;split;[unfold Yo;rewrite Gl;exact Hp|split;[exact Fits|]].
exact(proj1(YeC3 s t hp bs pl rows n bo arr tx log(BuilderKeyBuffer kb)_ _ _ Snap Lo End TxFit Dom Byte W)).
Qed.
 
Theorem Yiw1 {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YsL X m0 s bs pl rows n bo arr tx log kb ->YsL X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros builder Low M G addr FitKey Addr Run Beside.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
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
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply QgG.active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yivu X m0 fin t);[exact Exit|].
refine(Yivw X m0 en fin bs pl rows n bo arr tx log kb false row(Yx item)addr(n2w 1)rv Low Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)_ Body(Yivu X m0 s en bs pl rows n bo arr tx log kb Entry Beside)).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Theorem Yiw2 {F}X m0(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log kb rv:
let buf:=YE bs in let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->YcM s hp tab segments records zones ->
YaZ s bs pl rows n bo arr tx log builder ->
Ylr s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YwH segments buf 52 ->YeBt records zones buf 52 ->(forall b k,X b k ->YU b k buf 52) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
YsL X m0 s bs pl rows n bo arr tx log kb ->YsL X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf builder Low M Dir G Snapshot Sk Lo End Early Covered Away Apart Run Beside.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yo in H;rewrite P in H;injection H as<-.
destruct(YeDV s t hp tab segments records zones buf rv
(fun x stop more=>YaZ x bs pl rows n bo arr tx log builder/\YsL X m0 x bs pl rows n bo arr tx log kb)
M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj G Beside))as(_&_&_&_&_&_&Out).
- intros x y stop more Grow Data Dom Byte(Gr&Be).
assert(Keep:YdH x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
split;[exact(Y4r x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep)|].
exact(Yiw0 X m0 x y bs pl rows n bo arr tx log kb Lo End Early Apart Gr Gl Dom Byte Keep Be).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y4r s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeC3 s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU&Retained).
destruct(YeDY u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
+exact(proj1(Yd7l u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+refine(Yiw1 X m0 u mid bs pl rows n bo arr tx log kb Low Me Gu Fit Key Mark _).
exact(Yiw0 X m0 s u bs pl rows n bo arr tx log kb Lo End Early Apart G Gl Dom Byte W Beside).
- exact Run.
- exact Out.
Qed.

 
Theorem Yiw3 {F}X m0(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y1x pins ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YaZ u bs pl rows n bo arr tx log builder ->
YqD u bs pl rows n bo arr tx log builder buf segments records zones ->Ywb u tx pins ->
YcM u hp directory segments records zones ->
Ylr u hp bs pl rows n bo arr tx log builder segments records zones ->
Ycw segments records zones bs 80 ->
Ycw segments records zones tx 72 ->
Ycw segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywh u bs pl rows n bo arr tx log builder key 20) ->
(forall b len,X b len ->Ycw segments records zones b len) ->
YsL X m0 u bs pl rows n bo arr tx log buf ->YsL X m0 z bs pl rows n bo arr tx log buf.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand Guard(Words0&Gap&IndexX&front0&Hp0&Fits&SnapX).
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7P)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QEt.YPW)by(cbn[QEt.YPW map List.In]in*;tauto).
pose proof(Ye9J f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:YjS[]cmd=true/\YhI cmd=true/\excludes_site YlQ Yl2 cmd=true/\
keeps_key(strlit "bs")Ydj cmd=true/\keeps_key(strlit "ts")YAP cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)
|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yh guestFn_add_code_change)
|lookup_merge_table_body Look(Yh guestFn_add_storage_write)
|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yho cmd u z(w2n hp)rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:Ygd u).
{ exists hp;split;[exact H|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(cmd,u)
(Yn _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
destruct(IndexX hp old fresh H B T Gr)as(r' &Name' &_&_&Ready' &Apart' &Scratch' &SepX).
assert(Er:r=r').
{ apply(Y5U u hp hp);[exact(YaQ u hp r Ready)|exact(YaQ u hp r' Ready')|].
rewrite Name in Name';injection Name' as E;exact E. }
subst r'.
unfold Yo in Hp0;rewrite H in Hp0;injection Hp0 as<-.
set(held:=fun a=>active_record_cells bs tx(old++fresh)a \/YDH r a \/exists b len,X b len/\YB b len a).
set(frame:=Y56 held(memory u)).
pose proof Snapshot as(os&fs&O&Fs&Both&SepC).
destruct(YpQ u hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B T Gr)as(-> & ->).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[(q&len&Seg&Cell)|(q&len&In&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Yda u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- pose proof(Yda u hp r q len Ready Seg);unfold YB in Cell;lia.
- pose proof(Fits q len In);unfold YB in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEn en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEo en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEp en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yz)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Geometry:forall a,cells frame a ->exists b len,Ycw segments records zones b len/\YB b len a).
{ intros a[[Bcell|[Tcell|(q&b' &len&R&Seg&Cw)]]|[(b' &len&Seg&Cw)|(b' &len&In&Cw)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b',len;exact(conj(SepC q R b' len Seg)Cw).
- exists b',len;exact(conj(SeparatedRanges b' len Seg)Cw).
- exists b',len;exact(conj(Guard b' len In)Cw). }
assert(EntryDir:YeAh u frame).
{ refine(YeEa u hp directory key segments(YKu records zones)frame bs pl rows n bo arr tx log builder old fresh
(YeAm u hp directory segments records zones Dir)A Bound K Fit Words B T Gr _ _ _).
- intros peer b' len In Sg;assert(R:List.In peer(old++fresh))by(apply in_or_app;right;exact In);exact(proj1(SepC peer R b' len Sg)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj1(YeC6 segments records zones b' len a Pr C0)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj2(YeC6 segments records zones b' len a Pr C0)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->YeAh x frame)by(intros x Here;exact(YeEC cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE5 false)x ->YeAf x frame)by(intros x Here;apply YeAi;exact(YeEC cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeEK start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeEW cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here). }
split;[|split;[exact Gap|split]].
- intros q len a In Cell;rewrite Keep;[exact(Words0 q len a In Cell)|right;right;exists q,len;auto].
- intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeDM u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte(fun a Ow=>Keep a(or_introl Ow))B' T' Gr')as(<- & <-).
exists r;split.
+assert(KeyI:keeps_key(Yag false)YeEZ cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
rewrite(Yap _ _ vector_index_closed(cmd,u)C KeyI _ _ Run);exact Name.
+split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|exact SepX]]]]].
destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;left;exists base,len;auto.
- exists stop;split;[exact Ptr|split;[intros q len In;pose proof(Fits q len In);lia|]].
refine(proj1(YeDh u z hp stop bs pl rows n bo arr tx log builder _ _ _ _ _ _ SnapX(Y2J hp _ _ _)
(proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+split;[exact Dom|intros a Own;apply Keep;left;left;exact Own].
+split;[exact Dom|intros a Own;apply Keep;left;right;left;exact Own].
+intros xs ys X1 Y1 All peer base len a Inside Seg Own.
destruct(YpQ u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;left;right;right;exists peer,base,len;auto.
Qed.
End Q07.

Module Q1D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QC9 QUi QWw QLL QVl Qez Qem Qhv Qdf Qar QaB QkI QYV QkX QbR Qaw7 Qje QdV QqK QnQ QA2 QgK Qdc QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qdy QfQ Qao Qcv Qcq Qcs Qav QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QLb Qasj QUr Qyw QaI Qars Qaqi QW1 QlC QcU Qasp Qasr Qbj QlS Qbh Qbi Qass Qau6 Qau7 Qau8 Qes QiY QMm Qih Qau9 QGN Qaty QS1 Qb2 Qgm QiM Qeb QDi QJc Qsm Qno Qau0 Qau4 Qkp QaV Qgo Qai QfD Qg5 QgX QaN QcG Qe0 Qfh Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qaj QcT Qey QbQ Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qau Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qca QeR Qf3 QaC Qdz QfL QhZ Qkc QcB Qcw Qj0 QBV QXT QnR QX5 Qsr Qd7 QRp QYp QX6 QeG Qaue Qauf Qaug Qauh Q65 Qdd Qh5 Qaui Qsd Qauj Qauk QWG Qatq QauC Qgg Qf7 Qcj QiL QauA Qe9 QOY Q2c QGu Q0z QAz Q0A Q07.
Open Scope N_scope.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YhM:=(Yh guestFn_merge_tx_into_block).

 
Theorem Yiw4 {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf br tr dst src ret:
let builder:=BuilderKeyBuffer buf in let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial union_body s ->
YaZ s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder owns Low88 M At(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)
Bin Tin Sizes D S Dst Src Run(Words0&Gap&IX&hp&H' &Fits& (bx&by_&BR&TR&GR&SX)).
unfold Yo in H,H';rewrite H' in H;injection H as<-.
destruct(YpQ s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog).
set(extended:=fun b len=>owns b len \/(YZ index b len \/X b len)).
assert(WithIndex:YdP s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|[IndexPart|InX]]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold YU in Away|-*;tauto.
- exact(YQ0 X r(SX r I)b len p bytes InX Part). }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|InX]];[exact(Bounds b len O)| |exact(Fits b len InX)].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }

destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique.
destruct(YeHy initial s hp extended pre item(post++fresh)other
M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique ExtBounds t ret H' Al Limit WithIndex Run)
as(stop&arrays&Ptr&Align&Span&WideGroup&_&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a(or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
pose proof(YeI1 s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(Yczr pre item(post++fresh)arrays)as Same;rewrite<-ListEq in Same.
destruct(Yczs old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(B':List.Forall2(YaR t bs)(block_rows++[YaF])old').
{ refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(YaR t tx)tx_rows fresh').
{ refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
rewrite NewList in WideGroup.
assert(Group':YdP t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready&Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes(or_introl O)R)). }
assert(ND:List.NoDup(map Yx(old'++fresh'))).
{ rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:YaZ t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':YaB t stop index).
{ destruct IndexReady as(Lo&Width&Wide&Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(YfF s t hp stop _ _ _(table_lanes index)_ Live(proj1 Span)Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(IndexName':FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index))).
{ rewrite(Yap _ _(proj1 union_preserves_builder_index)(union_body,s)Code(proj2 union_preserves_builder_index)_ _ Run).
exact IndexName. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Keep b len a(or_introl(or_intror(or_intror In)))Cell);exact(Words0 b len a In Cell).
- intros top xs ys Ht Bx Tx' Gx;unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
destruct(YpQ t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|exact IndexCatalog]]]]]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
+exact(IndexApart b len p bytes(or_introl Prefix)Part).
+exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
+pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R)as A.
unfold YU in*;tauto.
- exists stop;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
exists old',fresh';split;[exact B'|split;[exact T'|split;[exact Group'|]]].
intros r I;pose proof(proj2(proj1 WideGroup r I))as Away.
apply(Yivv X r owns(w2n bs+80-88));[lia|left;unfold Ybq;auto 12| |];intros b len p bytes O R;
[exact(Away b len p bytes(or_introl O)R)|exact(Away b len p bytes(or_intror(or_intror O))R)].
Qed.
Theorem Yiw5 {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf off:
let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial(YMU off)s ->
List.In off[24;8;40;16;48] ->YaZ s bs pl rows n bo arr tx log builder ->
evaluate(YMU off,s)=(None,t) ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M At In G Run Beside.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeIF off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybl s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybl s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPY s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)
B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
apply(Yivu X m0 end_ t);[exact Exit|].
exact(Yiw4 X m0 initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body
(Yivu X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
End Q1D.

Module Q2s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp Qb2 Qgm QiM Qeb QDi QJc Qsm Qno QMJ QXT QnR QUr QX5 Qcw Qai Qan QcB Qaj QaV Qau QW1 QYp QX6 QeG Qxb QLb Q0h QS0 QVP QVI QWd Qjb Qh8 QdT QbO Qco Qjw Qvp Qag Qa9 QhV Qaug QTs QGN Qar Qdf Qem Qd7 Qhv QS1 QEt QI5 Q0u QUc Qeu Q0g QBU QzS QZY QLL Qu3 QZC Q0w QN1 Qb9 Qaz Qkp QC9 QUi QWw QVl QGu QaB Qsr QdV Qaue Qauf Qass Qasp Qauh Q65 Qaqi QgK Qdc QarS Qas7 Qasb Qasm QaO QbN Qft Qdy QfQ Qao Qcv Qcq Qcs Qav QaM QfO QrW Qax Qeq Qas0 Qasn Qaso QbR Qasj Qyw QaI Qars QkX QlC QcU Qasr Qbj QlS Qbh Qbi Qau6 Qau7 Qau8 Qes QiY QMm Qih Qau9 Qaty Qje QnQ QA2 QqK QkI QYV Qau0 Qau4 Qgo QfD Qg5 QgX QaN QcG Qe0 Qfh Qdu Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 QcT Qey QbQ Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qf3 QaC Qdz QfL QhZ Qkc Qj0 QBV Qdd Qh5 Qaui Qsd QWG Qatq QauC Qgg Qf7 Qcj QiL QauA Qe9 QOY Q0v Qez Q0z Qauj Qauk Q0A Q07 Q1D.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation YhM:=(Yh guestFn_merge_tx_into_block).

 
Theorem Yiw6(X:word 64->N->Prop)m0 input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
YaZ s bs pl rows n bo arr tx log builder ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywh s bs pl rows n bo arr tx log builder addr 20 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YsL X m0 s bs pl rows n bo arr tx log buf ->YsL X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder D start Root At Nib Nlo Floor High G Addr Fit Query U P Run Cut Be.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cs.
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Yph block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)
as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)];[exact(Yivu X m0 s t bs pl rows n bo arr tx log buf Fr Be)|].
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Ywh en bs pl rows n bo arr tx log builder addr 20)
by(change(Ywh(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeCT en fin bs pl rows n bo arr tx log builder addr(n2w 88)[]val Me Ge ltac:(change(w2n(n2w 88:word 64))with 88;lia)ltac:(change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia)
ltac:(intros off tab[])ltac:(intros off tab[])Arg Fit Q Mark)as(New&_).
pose proof(Yivx X m0 en fin bs pl rows n bo arr tx log buf addr val Low Me Ge Arg Fit Q Mark(Yivu X m0 s en bs pl rows n bo arr tx log buf Eq Be))as Bf.
assert(Gb:YaZ before bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib))by(rewrite(proj2(Yak _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaO _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
apply(Yivu X m0 last t bs pl rows n bo arr tx log buf Exit).
exact(Yivy X m0 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf nib rv D Full Nb Nlo U P Gb Floor High Read Time
(Yivu X m0 fin before bs pl rows n bo arr tx log buf Back Bf)).
Qed.
Theorem Yiw7(X:word 64->N->Prop)m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YsL X m0 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybo en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Ybo,en)=(None,fin) ->lower<=clock fin ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaZ u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywb u(w_ts w)pins ->
YqD u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcM u hp directory segments records zones ->
Ylr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycw segments records zones buf 64 ->
Yv1 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->
YsL X m0 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High Be D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbA=Some(ValWord buf)).
{ rewrite(YeCo body u _ Ce Full),<-(YeCo body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH YsP Ybo=true)Hit));exact Nib. }
destruct(Y8I en bo arr idx w W(YNu input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
assert(M0:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Full)as AtU.
assert(CutU:lower<=clock z).
{ pose proof(YaO _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia. }
assert(LowBs:w2n YG<=w2n(w_bs w))by lia.
assert(Low88:88<=w2n(w_bs w))by(change(w2n YG)with 2701132496 in LowBs;lia).
refine(proj1(YeF8 input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor(fun x=>YsL X m0 x(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf)
D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye6X pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ Be _ _ _)).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDK start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- exact CutU.
- intros p x1 y1 Piece Mx Kb Gx Do Ix.
exact(Yivt X m0 x1 y1 p buf(w_bs w)pl rows n bo arr(w_ts w)(w_log w)Piece Mx Kb ltac:(lia)Hi Gx Do Ix).
- intros x1 y1 addr rv AtX Gx Addr Fit Q Do Ix.
refine(Yiw6 X m0 input ctxt s0 k u x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf addr nib lower rv D AtU AtX Ni ltac:(lia)LowBs High Gx Addr Fit Q U P Do _ Ix).
pose proof(YaO _ _ _ _ AtX)as T;rewrite Run,Do in T;cbn[snd]in T;lia.
- intros x1 y1 rv AtX Kb Gx _ Do Ix.
refine(Yivz X m0 start x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf rv M0(Yae _ _ _ D)(Yn _ _ _ _ _ _ AtU AtX)_ ltac:(lia)Hi Align Kb Gx Do Ix).
change(w2n YG)with 2701132496 in LowBs;unfold sourceBase;lia.
Qed.
End Q2s.

Module QP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaae Qgm QDi QbA QT QU QQ QG Qad Qae Qdc Qas Qaq QaO QaQ.
Open Scope N_scope.
Import QarU QarX QaZN QaW QY QaH QZ QarY QgO Qcr QaC.

 
Definition Yiw8 w bo arr(X:word 64->N->Prop)b n:=YWQ w bo arr b n \/X b n.
Definition YZi {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F)w bo arr:=
(forall b n,X b n ->YU(w_log w)YJ b n) /\
(forall b n cell,X b n ->YB b n cell ->memory s cell=m0 cell) /\
exists hp a d e,Yo s hp/\(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
YdP s hp(Yiw8 w bo arr X)(Yczo w a d e).

Theorem Yiw9 {F} X m0(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->YZi X m0 s w bo arr ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZi X m0 t w bo arr.
Proof.
intros M State(Away&Same&hp&a&d&e&H&Fit&Group)Select L Bound T K V Run.
pose proof(Yd4O s bo arr idx w hp State H)as Size.
destruct(Ye6L s t bo arr idx w dest key val ret hp a d e(Yiw8 w bo arr X)M State H Group
ltac:(intros;left;assumption)ltac:(intros b n[Old|New];[exact(Size _ _ Old)|exact(Fit _ _ New)])Select L Bound T K V Run)
as(next&a' &d' &e' &N&Al&Span&G&Fm).
split;[exact Away|split].
- intros b n cell R C;rewrite(Fm b n cell(or_intror R)C);exact(Same b n cell R C).
- exists next,a',d',e';split;[exact N|split;[|exact G]].
intros b n R;destruct(Fit b n R)as(Lo&Len&Top);split;[exact Lo|split;[exact Len|lia]].
Qed.

Theorem YiwA {F} X m0(s t:state 64 F)w bo arr hp next:
YZi X m0 s w bo arr ->
Yo s hp ->Yo t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
Yxi s t hp(w_log w) ->YZi X m0 t w bo arr.
Proof.
intros(Away&Same&h&a&d&e&Ph&Fit&Group)Hp Next Grow D B Frame.
unfold Yo in Ph;rewrite Hp in Ph;injection Ph as<-.
split;[exact Away|split].
- intros b n cell R C;rewrite<-(Same b n cell R C);destruct(Fit b n R)as(_&_&Top);destruct C as(L&H).
apply Frame;[lia|intros(J1&J2);destruct(Away b n R)as[Before|After];lia].
- exists next,a,d,e;split;[exact Next|split].
+intros b n R;destruct(Fit b n R)as(Lo&Len&Top);split;[exact Lo|split;[exact Len|lia]].
+eapply(YczE s t hp next _ _ Group Grow D B);intros x Bound Out;apply(Frame x Bound).
apply(Out(w_log w)YJ);left;unfold YWQ,Yczi,journal_output_regions;auto 8.
Qed.
End QP2.

Module QQV.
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
Import HostMemory.
Import QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 QaS Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB Qol QT Qah QU Qcc Qan Qvb QmK Qre QQ Qaf Qc1 QJ Qwh QN QdS QjY Qay Qgm QDi QbA Qas Qaq Qdc Qcj Qb1 Qcl Qbs QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QcM QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QP2.
Open Scope N_scope.

 
Definition YiwB(world bs:word 64)item(rows:list table_instance)b n:=
(b=world/\n=w2n bs-w2n world) \/(b=bs/\n=80) \/YZ item b n \/
exists r,List.In r rows/\YZ r b n.

Definition YiwC(start s:state 64 HostMemory.HostMemory)(bs arr top:word 64)hp world item:=
Yo s hp/\Ya9 start world/\YbU s hp world item/\
Ycd s world bs/\
(forall b n,YZ item b n ->w2n b+n<=w2n top) /\
forall b len,YZ item b len ->
w2n b+len<=w2n bs \/(w2n arr+128<=w2n b/\
Yui s bs(fun old=>forall r,List.In r old ->forall c k,YZ r c k ->YU b len c k)).

Definition YiwD {F}(s:state 64 F)bs pl rows n bo arr ts log builder six index:=
exists hp fresh,Yo s hp/\
List.Forall2(YaR s bs)block_rows six/\YaR s bs YaF index/\
List.Forall2(YaR s ts)tx_rows fresh/\List.NoDup(map Yx((six++[index])++fresh)) /\
YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder ts)ts)((six++[index])++fresh).

Lemma YiwE {F}(s:state 64 F)bs pl rows n bo arr ts log builder:
YaZ s bs pl rows n bo arr ts log builder ->
exists six index,YiwD s bs pl rows n bo arr ts log builder six index.
Proof.
intros(hp&old&fresh&H&_&_&_&_&_&_&Old&Fresh&Dup&Group&_).
destruct(List.Forall2_app_inv_l _ _ Old)as(six&last&Six&Last& ->).
inversion Last as[|x index y rest Ix Nil];subst;inversion Nil;subst.
exists six,index,hp,fresh;exact(conj H(conj Six(conj Ix(conj Fresh(conj Dup Group))))).
Qed.

Lemma YiwF(xs:list table_instance)r q:List.NoDup(map Yx xs) ->
forall ys zs,xs=ys++zs ->List.In r ys ->List.In q zs ->Yx r<>Yx q.
Proof.
intros Dup ys zs ->R Q Eq;rewrite map_app in Dup;revert Dup R;induction ys as[|y ys IH];cbn[map List.app List.In];[tauto|].
intros Dup;inversion Dup as[|? ? Out Rest];subst;intros[->|R];[|exact(IH Rest R)].
apply Out;apply in_or_app;right;rewrite Eq;exact(List.in_map Yx zs q Q).
Qed.

Lemma YiwG(start s:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp world item six index:
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n(w_log w) ->sourceBase<=w2n world ->
YiwD s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder six index ->
YiwC start s(w_bs w)arr(w_ts w)hp world item ->
YZi(YiwB world(w_bs w)item six)(memory s)s w bo arr.
Proof.
intros St LogBs Base(h&fresh&H&Six&Ix&Fresh&Dup&Group)(Hp&Work&Cache&Place&Top&Gap).
unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof St as(h&a&d&e&H&_&_&_&_&_&_&_&Low&Key&Past&Out&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_&Bslot&Rd&Wr&_&_&Sep&Gr).
unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&Edge&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(WB:w2n world+40<=w2n(w_bs w))by lia.
assert(SixSpan:forall r b len,List.In r six ->YZ r b len ->w2n b+len<=w2n hp/\88<=w2n b/\24<=len).
{ intros r b len In Seg;pose proof(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))as Rr.
destruct Rr as(Lo&_&Wide&Contents);destruct(Yha _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L&Z&R).
unfold sourceBase in Lo;lia. }
split;[|split].
- intros b len[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]];unfold YU.
+right;lia.
+destruct(Sep(w_log w)YJ ltac:(unfold journal_output_regions;auto 8));unfold YU in*;lia.
+destruct(Gap b len Seg)as[Early|(Late&_)];[right;lia|left;lia].
+refine(proj2(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In))(w_log w)YJ b len _ Seg).
left;unfold Ybq,journal_output_regions;auto 12.
- intros b len cell _ _;reflexivity.
- exists hp,a,d,e;split;[exact Hp|split].
+intros b len[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]].
*unfold sourceBase in Base;lia.
*unfold sourceBase in Base;lia.
*destruct Ready as(Lo&_&Wide&Contents);destruct(Yha _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L&Z&R);unfold sourceBase in Lo;lia.
*destruct(SixSpan r b len In Seg);lia.
+split;[|exact(proj2 Gr)].
intros q Q;split;[exact(proj1(proj1 Gr q Q))|].
intros b len c k[Old|New]SegQ;[exact(proj2(proj1 Gr q Q)b len c k Old SegQ)|].
pose proof(Yda s hp q c k(proj1(proj1 Gr q Q))SegQ)as(Lq&Rq).
assert(Index:index=Ymn(w_bt w)a).
{ assert(E:[index]=[Ymn(w_bt w)a]);[|injection E as E;exact E].
eapply(YuE s hp hp(w_bs w)[YaF]);
[constructor;[exact Ix|constructor]|constructor;[split;[exact Bslot|split;reflexivity]|constructor]| |].
- intros r[<-|[]];exact(proj1(proj1 Group index ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity))).
- intros r[<-|[]];exact(proj1(proj1 Gr _ ltac:(left;reflexivity))). }
assert(QLow:w2n(w_bs w)+80<=w2n(Yx q))by(destruct Q as[<-|[<-|[<-|[]]]];cbn[Yx Ymn];lia).
destruct New as[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]].
*left;lia.
*left;lia.
*destruct(Gap b len Seg)as[Early|(Late&Rows)];[left;lia|].
destruct Q as[<-|Q];[|left;specialize(Top b len Seg);destruct Q as[<-|[<-|[]]];cbn[Yx Ymn]in Lq;lia].
rewrite<-Index in SegQ.
refine(Rows hp(six++[index])_ _ index ltac:(apply in_or_app;right;left;reflexivity)c k SegQ).
{ apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]]. }
{ intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))). }
*destruct Q as[<-|Q].
{ rewrite<-Index in SegQ.
refine(proj2 Group index r ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;apply(YiwF _ r index Dup six([index]++fresh)ltac:(now rewrite<-app_assoc)In);left;reflexivity. }
assert(Which:exists z,List.In z fresh/\Yx z=Yx q/\z=q).
{ assert(Two:List.Forall2(YaR s(w_ts w))(List.firstn 2 tx_rows)[Ymn(w_rd w)d;Ymn(w_wr w)e]).
{ constructor;[split;[exact Rd|split;reflexivity]|constructor;[split;[exact Wr|split;reflexivity]|constructor]]. }
rewrite<-(List.firstn_skipn 2 tx_rows)in Fresh.
destruct(List.Forall2_app_inv_l _ _ Fresh)as(two&more&Fr2&_& ->).
assert(E:two=[Ymn(w_rd w)d;Ymn(w_wr w)e]).
{ refine(YuE s hp hp(w_ts w)_ _ _ Fr2 Two _ _).
- intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;right;apply in_or_app;left;exact Z))).
- intros z Z;exact(proj1(proj1 Gr z ltac:(right;exact Z))). }
subst two;exists q;split;[apply in_or_app;left;exact Q|split;reflexivity]. }
destruct Which as(z&Z&_& ->).
refine(proj2 Group q r ltac:(apply in_or_app;right;exact Z)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;exact(YiwF _ r q Dup(six++[index])fresh eq_refl ltac:(apply in_or_app;left;exact In)Z).
Qed.

 
Lemma YiwH(start s t:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp top world item six index:
withdrawal_tables t bo arr idx w ->sourceBase<=w2n world ->
YiwD s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder six index ->
YiwC start s(w_bs w)arr(w_ts w)hp world item ->
YZi(YiwB world(w_bs w)item six)(memory s)t w bo arr ->
Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YdV start t(w_bs w)arr.
Proof.
intros Tt Base(h&fresh&H&Six&Ix&Fresh&Dup&Group)(Hp&Work&Cache&Place&Top&Gap)(_&Same&h' &a&d&e&Ht&Fit&Gt)Ptr Grow Dom Byte Name.
unfold Yo in H;rewrite Hp in H;injection H as<-.
unfold Yo in Ht;rewrite Ptr in Ht;injection Ht as<-.
pose proof Tt as(h&at_&dt&et&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bgap&_&_&_&_&_&_&Bslot&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Edge&_).
pose proof Slot as Slot0;unfold Yj in Slot0;rewrite Eq in Slot0;injection Slot0 as Et.
assert(WB:w2n world+40<=w2n(w_bs w))by(rewrite Et in Edge;lia).
pose proof(w2n_lt(w_bs w))as BsMax.
assert(Sixt:forall r b len x,List.In r six ->YZ r b len ->YB b len x ->memory t x=memory s x).
{ intros r b len x In Seg C;apply(Same b len x);[right;right;right;exists r;exact(conj In Seg)|exact C]. }
assert(HeadT:forall off,off+8<=80 ->Yj t(w_bs w)off=Yj s(w_bs w)off).
{ intros off B;unfold Yj;apply(Same(w_bs w)80);[right;left;split;reflexivity|].
destruct(Fit(w_bs w)80 ltac:(right;left;split;reflexivity))as(_&_&R).
unfold YB;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
exists top,world,item;split;[exact Ptr|split;[exact Work|split;[|split]]].
- refine(Yis s t hp top world item Cache Grow Name Dom Byte _).
intros b len x[(-> & ->)|Seg]C.
+apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold YB in*;lia].
+apply(Same b len);[right;right;left;exact Seg|exact C].
- exists lo,hi;split;[exact Min|].
refine(Yrg s t world(w_bs w)lo hi tab Forest Eq ltac:(rewrite Et;lia)_).
intros x L R;apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold YB;lia].
- intros b len Seg;destruct(Gap b len Seg)as[Early|(Late&Rows)];[left;exact Early|right;split;[exact Late|]].
assert(SixRep:List.Forall2(YaR t(w_bs w))block_rows six).
{ assert(Offs:forall row,List.In row block_rows ->record_offset row+8<=80).
{ intros row In;cbn[block_rows List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];try lia;contradiction. }
clear -Six HeadT Dom Offs;revert Offs;induction Six as[|row r rs xs R Rest IH];intro Offs;constructor.
- destruct R as((D&W) &By&St);split;[split;[rewrite Dom;exact D|rewrite HeadT by(apply Offs;left;reflexivity);exact W]|exact(conj By St)].
- apply IH;intros q Q;apply Offs;right;exact Q. }
assert(SixReady:YdP t top(fun _ _=>False)six).
{ refine(Yw6 s t hp top _ six _ Grow Dom Byte _).
- split;[intros r In;split;[exact(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))|intros ? ? ? ? []]|].
intros r q R Q;apply(proj2 Group);apply in_or_app;left;apply in_or_app;left;assumption.
- intros r c k x In SegR C;exact(Sixt r c k x In SegR C). }
intros top' items Rep ItemsReady.
assert(E:items=six++[Ymn(w_bt w)a]).
{ refine(YuE t top' top(w_bs w)_ items _ Rep _ ItemsReady _).
- apply List.Forall2_app;[exact SixRep|constructor;[split;[exact Bslot|split;reflexivity]|constructor]].
- intros r R;apply in_app_or in R as[R|[<-|[]]];[exact(proj1(proj1 SixReady r R))|exact(proj1(proj1 Gt _ ltac:(left;reflexivity)))]. }
subst items;intros r R c k SegR;apply in_app_or in R as[R|[<-|[]]].
+refine(Rows hp(six++[index])_ _ r ltac:(apply in_or_app;left;exact R)c k SegR).
*apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]].
*intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))).
+refine(proj2(proj1 Gt _ ltac:(left;reflexivity))b len c k _ SegR).
right;right;right;left;exact Seg.
Qed.
End QQV.

Module Qcma.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 QmP Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QIM QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z QaYE QPl QmK QaYc QVr QcH QuB QcC2 Qrm Qwt QEV.

Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).

 



 



 



Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

 



 



 
End Qcma.

Module Q1E.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 QmP Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QIM QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z QaYE QPl QmK QaYc QVr Qrm QcH Qwt QuB QcC2 QEV.

Import Q6V Qahk Qlr Qanu Qana QuS Qe9 Qh5 Qkp QBI Qgj Qqr QpF Qlt QvH Qno.


Import Q7D Q8B Q73 Q4K Q8C Q2G Qou QaZH QaZK QaZL QaZM QaZN QDi QgO Qaad Qaae QiX Qaai Qaaj Qaak QAa QRg QVj Qbg QarY QbNw QbNv QbNx QbNz Qauo QbO2 QbO5 QbO3 QYF QagM Qaag QagN QbOA QbOB QbOC QasJ Qhm QaIk Qds QZM QbOF QZR QRp QCU QiL QaZD QasA Quw QasB QDG Qqd Qaaf QLF Qgv QdI QiZ Qo0 QH8 QasE QasF QasG QasH QasI QasK QZB Qrr QS0 Q0M Q0k QWd QeG.

Import QLG Q0l QMJ QaZ6.


Import Qtf QZZ Qcma Qavc QY9 QRu Q3Q QdE Q0N QlK Qh8.
Open Scope N_scope.
Local Opaque Yi guestAst.

Example tail_keeps_nibble:keeps_key YaH YsP Yem=true/\
keeps_key YaH YsP YiU=true.
Proof. vm_compute;split;reflexivity. Qed.

 



 
End Q1E.

Module Q0B.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yqs)(functions guestAst)&&keeps_key k Yqs after_block_read)YwA=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Import QarY QbV QP2.
 
Definition YiwI {F}(start:state 64 F)(X:word 64->N->Prop):=
forall out p en nib b n,reached QG.entry_call start Yas out ->reached Yas out p en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->X b n ->w2n YG<=w2n b/\w2n nib+64<=w2n b.
Theorem YiwJ X m0 input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->YZi X m0 en w bo arr ->
(forall b n,X b n ->w2n YG<=w2n b/\w2n nib+64<=w2n b) ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YZi X m0 last w bo arr.
Proof.
intros D start At St(Away&Same&h&aa&dd&ee&P0&FitX&Group)Above Order Nib Nlo U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(YP _ _ Code _ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Old:forall x,w2n YG<=w2n x ->w2n nib+64<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L N H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
unfold Yo in P0;rewrite Hp in P0;injection P0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Away|split].
- intros b n x R[Lo Hx];destruct(Above b n R)as(A1&A2);destruct(FitX b n R)as(_&_&Top).
rewrite(Old x)by lia;exact(Same b n x R(conj Lo Hx)).
- exists next,aa,dd,ee;split;[exact H|split].
+intros b n R;destruct(FitX b n R)as(L&Z&Top);split;[exact L|split;[exact Z|lia]].
+apply(Yw6 en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yda en hp row b n(proj1(proj1 Group row In))Seg)as(L&R).
apply Old;[| |lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yx Ymn]in L;lia.
Qed.
End Q0B.

Module Qcmb.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab QarY QbNv QAa Qaak Qay QP2.
Theorem YiwK {F} X m0(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->YZi X m0 s w bo arr ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YZi X m0 t w bo arr.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YiwA X m0 s en w bo arr hp next Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Yiw9 X m0 en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(YZi X m0(Yl t)w bo arr);rewrite Frame;exact Out.
Qed.
Lemma YiwL {F} X m0(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->YZi X m0 s w bo arr ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
YZi X m0 t w bo arr.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YZi X m0 en w bo arr)by(exact Pass).
change(YZi X m0 z w bo arr);destruct f;
first[exact(Yiw9 X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(YiwK X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qcmb.

Module Qcmc.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QarY QbNw QbNv QbNx QbNz Qauo Qb1 QbO2 Qar QP2 Qcmb.
Section PassiveCommit.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w/\YZi X m0 s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E S;change(withdrawal_complete_tables_layout(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd4e F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd4f bo arr idx w s t Mem G D B St)|].
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yo t hp)by(unfold Yo;now rewrite G).
exact(YiwA X m0 s t w bo arr hp hp Pass H Ht(N.le_refl _)D B(fun x _ _=>f_equal(fun m=>m x)Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd4i s t bo arr idx w f key v addr val M W L H K V Run)|exact(YiwL X m0 s t bo arr idx w f key v addr val M W P L H K V Run)].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(YjD _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YO9 s t ret M(Yd4d _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaD(Yzk(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4j s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Clear);exact A).
destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(YjD _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(YjD _ _ _ _ End)).
destruct(Yqd _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4j b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.
End Qcmc.

Module Qcmd.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qqd QzF QarY QbNv QP2.
Theorem YiwM {F} X m0(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygf s ->
withdrawal_tables s bo arr idx w ->YZi X m0 s w bo arr ->evaluate(Ygf,s)=(None,t) ->YZi X m0 t w bo arr.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygd s).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Ygf,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc1 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVj(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YiwA X m0 s t w bo arr hp next Pass Hp Pt Size Dom Byte).
intros x Old _;apply(YcaS s t hp Ms Hp Hi Run);lia.
Qed.
End Qcmd.

Module Qcme.
Import QBV Qar.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc Quw QbV Qaj.
Local Opaque guestAst Yi.
Import Qcmc QbO7 QbNx QnR QP2 Q0B Qcmd.
Section Lift.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout X m0)s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaD(YDV BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout X m0)u t _ _ _ _(YjD _ _ _ _ End));exact((write_complete_return_layout X m0)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout X m0)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout X m0)en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout X m0)last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout X m0)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout X m0)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout X m0)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout X m0)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout X m0)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout X m0)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout X m0)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout X m0)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YEf input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd4o input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
exact(YiwJ X m0 input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) (fun b n=>XF out _ en nib b n Out Visit Nib)Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qcme.

Module Qcmf.
Import QbO6 Qar.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc Quw QbV Qaj.
Local Opaque guestAst Yi.
Import Qcme QDG Qqd Qfd QbO9 Qcmc QbNx Qaup QP2 Q0B Qcmd.
Section Complete.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout X m0)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout X m0)input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Here((complete_tables_at_frame_layout X m0)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout X m0)z b _ _ _ _ eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout X m0)mid t _ _ _ _(eq_trans Exit(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye8E start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)Call)|].
exact(YiwM X m0 start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call).
Qed.
End Complete.
End Qcmf.

Module Qcmg.
Import QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmf Qcmc QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QP2 Q0B Qcmd.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Section Complete.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout X m0 s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
Y19 s t ->memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp(w_log w) ->
withdrawal_complete_tables_layout X m0 t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W;split;[exact(Yd4N s t bo arr idx w hp next St H N A Span Gl D B W)|exact(YiwA X m0 s t w bo arr hp next Pass H N(proj1 Span)D B W)].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4W,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4W b)in Next.

assert(Zs:(withdrawal_complete_tables_layout X m0)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout X m0)input ctxt s0 k out _ z bo arr idx w addr lower ret D XF Out Enter((complete_tables_at_frame_layout X m0)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout X m0)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye8Y&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVn b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVl b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout X m0)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybj _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzk(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4k mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout X m0)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(YjD _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout X m0)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout X m0)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qcmg.

Module Qcmh.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmf Qcmc QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmg QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QP2 Q0B Qcmd.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change((withdrawal_complete_tables_layout X m0)z bo arr idx w);exact((output_withdrawal_credit_complete_layout X m0)input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Path((complete_tables_at_frame_layout X m0)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout X m0)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yym _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yym _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOg)=_=>set(b:=YOg)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8a _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya4 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygp rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout X m0)en bo arr idx w)by(exact((complete_tables_same_layout X m0)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout X m0)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D XF Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya4 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout X m0)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout X m0)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiwI start X ->
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout X m0)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D XF Out Here((complete_tables_at_frame_layout X m0)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
End Qcmh.

Module Q1i.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.


Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).

 

Example output_after_state_init:Ye7 Yd3 YcPo YMJ Yas=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YiwN input ctxt s0 k out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->
FLOOKUP(globals out)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init output_after_state_init At)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct tail_keeps_nibble as(Kt&_).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Reach)Kt Sub)).
exact(Y20 input ctxt s0 k st D Reach).
Qed.
Example output_keeps_nibble:keeps_key YaH YsP Yas=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YiwO input ctxt s0 k world X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start world ->(forall b n,X b n ->w2n world<=w2n b) ->YiwI start X.
Proof.
intros D start(Low&_&_&nib0&Nib0&Above)Over out p en nib b n Out Path Nib R.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Out)output_keeps_nibble Path)),
(YiwN input ctxt s0 k out D Out)in Nib.
change(FLOOKUP(globals(YcC start))YaH=Some(ValWord nib))in Nib;rewrite Nib0 in Nib;injection Nib as<-.
specialize(Over b n R);lia.
Qed.

Lemma YiwP(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Y6H s t hp bs ->YdV start s bs arr ->
exists world item,YiwC start t bs arr hp top world item/\
forall b len,YZ item b len ->w2n world<=w2n b.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists world,item;split.
2:{ intros b len Seg;pose proof(Yda s hp item b len Ready Seg);lia. }
refine(conj T(conj Work(conj _(conj _(conj _ _))))).
- refine(Yis s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;exact(proj2(proj2(Fit b len(or_intror Seg)))).
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(Yexq s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Example credit_loop_keeps_world:keeps_key(strlit "ws")Ynj(While withdrawal_guard withdrawal_iteration)=true.
Proof. vm_compute;reflexivity. Qed.

 
End Q1i.

Module QYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaae Qgm QDi QbA QT QU QQ QG Qad Qae Qdc Qas Qaq QaO QaQ.
Open Scope N_scope.
Import QarU QarX QaZN QaW QY QaH QZ QarY QgO Qcr QaC Qabf QeP Qcp QjI Qg6 Qcj Qb2 QapG QpK QaI Qbj.

 
Definition YiwQ {F}(s:state 64 F)w:=YcG s(w_bs w).

Lemma YiwR {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->YiwQ s w ->Yo s hp ->
exists a d e,YaP s hp(Ymn(w_bt w)a) /\
YdP s hp(YWQ w bo arr)(Yczo w a d e).
Proof.
intros St(cap&r&H&Slot&R&W)Hp.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct St as(h&a&d&e&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&_&_&_&_&_&Gr).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(E:r=Ymn(w_bt w)a).
{ refine(Y5U s hp hp r _(proj1 R)(YaQ s hp _(proj1(proj1 Gr _ ltac:(left;reflexivity))))_).
pose proof(proj2 Slot)as X;pose proof(proj2 Bslot)as Y;unfold Yj in X,Y;rewrite Y in X;injection X as X;symmetry;exact X. }
subst r;exists a,d,e;exact(conj R Gr).
Qed.

Theorem YiwS {F} (s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->YiwQ s w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YiwQ t w.
Proof.
intros M State Linked Select L Bound T K V Run.
pose proof State as(hp&_&_&_&H&Al&Hi&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&End&_&Bslot&_).
destruct(YiwR s bo arr idx w hp State Linked H)as(a&d&e&R&Group).
pose proof(Yd4O s bo arr idx w hp State H)as Size.
destruct(Ye6L s t bo arr idx w dest key val ret hp a d e(YWQ w bo arr)M State H Group
ltac:(intros;assumption)Size Select L Bound T K V Run)as(next&a' &d' &e' &N&Aln&Span&G&Fm).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(OwnBs:YWQ w bo arr(w_bs w)80)by(apply Yczn;unfold header_segment;auto).
assert(SlotT:Yan t(w_bs w)72(w_bt w)).
{ destruct Bslot as(Dm&W);split;[rewrite Dom;exact Dm|].
unfold Yj in*;rewrite(Fm _ _ _ OwnBs);[exact W|].
destruct(Size _ _ OwnBs)as(_&_&Top);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(classic(dest=w_bt w))as[->|Other].
- destruct(Yd77 s t hp(Ymn(w_bt w)a)key _ ret R H Al Hi ltac:(cbn[Yau Yx Ymn];lia)M T K V Run)
as[Same|(nodes&order&stop&P&_&Moved)].
+exists next,(Ymn(w_bt w)a);split;[exact N|split;[exact SlotT|split;[exact(Yqr t hp next _(proj1 Span)Same)|reflexivity]]].
+exists stop,(relocated_row(Ymn(w_bt w)a)hp nodes order);split;[exact P|split;[exact SlotT|split;[exact Moved|reflexivity]]].
- assert(Keep:forall b n x,YZ(Ymn(w_bt w)a)b n ->YB b n x ->memory t x=memory s x).
{ assert(Query:forall cell,Ycy key 20 cell ->exists b n,YWQ w bo arr b n/\YB b n cell)by exact(Yd4P w bo arr key L Bound).
assert(Work:forall target others,Yx target=dest ->Yau target=20 ->
(forall q,List.In q others ->Yx target<>Yx q) ->
(forall q,List.In q(target::others) ->List.In q(Yczo w a d e)) ->List.In(Ymn(w_bt w)a)others ->
forall b n x,YZ(Ymn(w_bt w)a)b n ->YB b n x ->memory t x=memory s x).
{ intros target others Addr Bytes Diff Included Here b n x Seg C.
destruct(YcTh s t hp(YWQ w bo arr)target others key val ret(YczD _ _ _ _ _ Included Group)Diff Size
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(q&z&O&Cq);exists q,z;split;[left;exact O|exact Cq])
ltac:(rewrite Bytes;pose proof(w2n_lt(w_bs w));lia)H Al Hi M ltac:(rewrite Addr;exact T)K V Run)as(_&_&_&_&_&_&Frame).
apply(Frame b n x);[right;exists(Ymn(w_bt w)a);exact(conj Here Seg)|exact C]. }
destruct Select as[Bad|[->| ->]];[contradiction| |].
- refine(Work(Ymn(w_rd w)d)[Ymn(w_bt w)a;Ymn(w_wr w)e]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)).
- refine(Work(Ymn(w_wr w)e)[Ymn(w_bt w)a;Ymn(w_rd w)d]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)). }
exists next,(Ymn(w_bt w)a);split;[exact N|split;[exact SlotT|split;[|reflexivity]]].
exact(Yqr t hp next _(proj1 Span)(Yep s t hp _ R Dom Byte Keep)).
Qed.

 
Theorem YiwT {F} (s t:state 64 F)w bo arr idx hp next:
withdrawal_tables s bo arr idx w ->YiwQ s w ->
Yo s hp ->Yo t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->~(w2n(w_log w)<=w2n x<w2n(w_log w)+YJ) ->memory t x=memory s x) ->YiwQ t w.
Proof.
intros State Linked Hp Next Grow D B Frame.
destruct(YiwR s bo arr idx w hp State Linked Hp)as(a&d&e&R&Group).
pose proof State as(h&_&_&_&H&Al&Hi&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&End&_&Bslot&_&_&_&_&Sep&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
exists next,(Ymn(w_bt w)a);split;[exact Next|split;[|split;[|reflexivity]]].
- destruct Bslot as(Dm&W);split;[rewrite D;exact Dm|].
assert(Off:w2n(w_bs w+n2w 72)%w=w2n(w_bs w)+72)by(apply Yq;pose proof(w2n_lt hp);lia).
unfold Yj in*;rewrite Frame;[exact W|rewrite Off;lia|rewrite Off;lia|].
rewrite Off;pose proof(Sep(w_log w)YJ ltac:(unfold journal_output_regions;auto 8))as X;unfold YU in X;lia.
- refine(Yqr t hp next _ Grow(Yep s t hp _ R D B _)).
intros b n x Seg(Lo&Up).
pose proof(proj1 Group(Ymn(w_bt w)a)ltac:(left;reflexivity))as(Ready&Away).
destruct(Yda s hp _ b n Ready Seg)as(Low&Top);cbn[Yx Ymn]in Low.
pose proof(Away(w_log w)YJ b n ltac:(unfold YWQ,Yczi,journal_output_regions;auto 8)Seg)as X.
unfold YU in X;apply Frame;lia.
Qed.
End QYj.

Module Qcmi.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab QarY QbNv QAa Qaak Qay Qg6 QYj.
Theorem YiwU {F} (s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->YiwQ s w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YiwQ t w.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YiwT s en w bo arr idx hp next State Passive H Hn(proj1 Span)D B(fun x _ R Away=>Write x R Away))as Entry.
pose proof(YiwS en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
exact(Ynh fin t(w_bs w)Frame Out).
Qed.
Lemma YiwV {F} (s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->YiwQ s w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
YiwQ t w.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YiwQ en w)by(exact(Ynh s en(w_bs w)eq_refl Pass)).
refine(Ynh z(set_locals(locals s)z)(w_bs w)eq_refl _);destruct f;
first[exact(YiwS en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(YiwU en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qcmi.

Module Qcmj.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QarY QbNw QbNv QbNx QbNz Qauo Qb1 QbO2 Qar Qg6 QYj Qcmi.
Section PassiveCommit.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w/\YiwQ s w.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E(S&L);split;[change(withdrawal_tables(Yl t)bo arr idx w);rewrite E;exact S|exact(Ynh s t(w_bs w)E L)]. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd4e F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd4f bo arr idx w s t Mem G D B St)|].
pose proof St as St0.
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yo t hp)by(unfold Yo;now rewrite G).
exact(YiwT s t w bo arr idx hp hp St0 Pass H Ht(N.le_refl _)D B(fun x _ _ _=>f_equal(fun m=>m x)Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd4i s t bo arr idx w f key v addr val M W L H K V Run)|exact(YiwV s t bo arr idx w f key v addr val M W P L H K V Run)].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(YjD _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YO9 s t ret M(Yd4d _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaD(Yzk(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4j s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Clear);exact A).
destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(YjD _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
refine(complete_tables_at_frame_layout last(QaD.YcQ u last(strlit "e"))bo arr idx w eq_refl _);apply(complete_tables_at_frame_layout z last _ _ _ _(YjD _ _ _ _ End)).
destruct(Yqd _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4j b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.
End Qcmj.

Module Qcmk.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yqs)(functions guestAst)&&keeps_key k Yqs after_block_read)YwA=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Import QarY QbV QYj.
Theorem YiwW input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->YiwQ en w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YiwQ last w.
Proof.
intros D start At St Linked Order Nib Nlo U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(YP _ _ Code _ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&_).
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YiwT en last w bo arr idx hp next St Linked Hp H(proj1 Span)Dom Byte).
intros x L R _;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi R Nib);try assumption;lia.
Qed.
End Qcmk.

Module Qcml.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qqd QzF QarY QbNv QYj.
Theorem YiwX {F} (start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygf s ->
withdrawal_tables s bo arr idx w ->YiwQ s w ->evaluate(Ygf,s)=(None,t) ->YiwQ t w.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygd s).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Ygf,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc1 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVj(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YiwT s t w bo arr idx hp next St Pass Hp Pt Size Dom Byte).
intros x _ Old _;apply(YcaS s t hp Ms Hp Hi Run);lia.
Qed.
End Qcml.

Module Qcmm.
Import QBV Qar.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc Quw QbV Qaj.
Local Opaque guestAst Yi.
Import Qcmj QbO7 QbNx QnR QYj Qcmk Qcml.
Section Lift.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout)s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaD(YDV BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout)u t _ _ _ _(YjD _ _ _ _ End));exact((write_complete_return_layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout)en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout)last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YEf input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd4o input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
exact(YiwW input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qcmm.

Module Qcmn.
Import QbO6 Qar.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc Quw QbV Qaj.
Local Opaque guestAst Yi.
Import Qcmm QDG Qqd Qfd QbO9 Qcmj QbNx Qaup QYj Qcmk Qcml.
Section Complete.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout)mid t _ _ _ _(eq_trans Exit(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye8E start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)Call)|].
exact(YiwX start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call).
Qed.
End Complete.
End Qcmn.

Module Qcmo.
Import QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QYj Qcmk Qcml.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Lemma YiwY {F}(s:state 64 F)ls bo arr idx w:
withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout(set_locals ls(dec_clock s))bo arr idx w.
Proof. exact(complete_tables_at_frame_layout s(set_locals ls(dec_clock s))bo arr idx w eq_refl). Qed.
Section Complete.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
Y19 s t ->memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp(w_log w) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W;split;[exact(Yd4N s t bo arr idx w hp next St H N A Span Gl D B W)|exact(YiwT s t w bo arr idx hp next St Pass H N(proj1 Span)D B(fun x _ R Away=>W x R Away))].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4W,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4W b)in Next.

assert(Zs:(withdrawal_complete_tables_layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YiwY s _ bo arr idx w Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye8Y&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVn b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVl b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybj _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzk(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4k mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(YjD _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qcmo.

Module Q0C.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout z g bo arr idx w eq_refl _)end;exact((output_withdrawal_credit_complete_layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yym _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yym _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOg)=_=>set(b:=YOg)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8a _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya4 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygp rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout)en bo arr idx w)by(exact((complete_tables_same_layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya4 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout last g bo arr idx w Exit _)end;exact((complete_tables_at_frame_layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
End Q0C.

Module QU9.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


 
Definition YiwZ(start en:state 64 HostMemory.HostMemory)bo arr idx w pl rows n buf cell pins nib directory floor:=
withdrawal_tables en bo arr idx w/\
system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\
YaZ en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Ywb en(w_ts w)pins/\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\
FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=floor/\w2n YG<=floor/\
YdV start en(w_bs w)arr/\YcG en(w_bs w).

 
Lemma Yiwa {F}(s t:state 64 F)bs hp top:
88<=w2n bs ->w2n bs+80<=w2n hp ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcG s bs ->YcG t bs.
Proof.
intros Low Room H T Grow Dom Byte Keep(h&r&Ptr&Slot&R&W).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(bs+n2w 72)%w=w2n bs+72)by(apply Yq;pose proof(w2n_lt hp);lia).
exists top,r;split;[exact T|split;[|split;[|exact W]]].
- destruct Slot as(D&V);split;[rewrite Dom;exact D|unfold Yj in*;rewrite Keep;[exact V|rewrite Off;lia|rewrite Off;lia]].
- refine(Yqr t hp top r Grow(Yep s t hp r R Dom Byte _)).
intros b n x Seg(Lo&Hi);pose proof(proj1 R)as(Base&_&Wide&Content).
destruct(YcA s hp _ _ _ _ Content Base Wide b n Seg)as(L&_&E).
apply Keep;lia.
Qed.
End QU9.

Module QQh.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbO QU Qco.
Import Parameters.
Import QG QQ Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qau QY Qan Qac Qas QaW.
Import alignment.
Import Qbt Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import QcB.
Import ffi.
Import QKd Qjw Qdf Qd7 Qcj Qb9 Qe9 Qh5 QDi QeG QMJ QVP QVI QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1.


Import QWw QdT.
Import QAz QfZ QbA Qa5 Qaq QZ Qcl Qbs Qbb QcF Qbd Qwm Qae Qah Qdv QoK QRp Qb2 Qgm QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QaV QW1 QYp QX6 Qxb QLb Q0h QS0 QWd Qjb Qh8 Qvp Qag Qa9 QTs QI5 QGN QZY QWG Qkp QC9 QUi QVl QaB Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qax Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey QbQ Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QaC Qdc Qdz QfL QhZ Qkc QfQ Qcs Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QqK QaO.
Import QOY Q0A Q07 Q1D Q2s Q0z Qez QGu Qhv Qem.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation YhM:=(Yh guestFn_merge_tx_into_block).

 
 
Definition YKE {F}(X:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcM s hp directory segments records zones/\
Ylr s hp bs pl rows n bo arr tx log builder segments records zones/\
YqD s bs pl rows n bo arr tx log builder buf segments records zones/\
Yv1 directory records zones floor/\floor<=w2n hp/\
YRd segments records zones bs tx buf cell/\
forall b len,X b len ->Ycw segments records zones b len.
Lemma Yiwb {F}X(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->YKE X s bs pl rows n bo arr tx log buf cell directory floor ->
YKE X t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(Yt1 s t hp directory segments records zones Frame Dir).
- split.
+change(Ylr(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(YeDl s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.

Theorem Yiwc {F}X(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YMU off)s ->
List.In off[24;8;40;16;48] ->YaZ s bs pl rows n bo arr tx log builder ->
YKE X s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YMU off,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YKE X t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeIF off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybl s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybl s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPY s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)
B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(Yiwb X s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Guard).
destruct(YeID initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybq;right;right;right;right;right;auto).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(Yiwb X end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycw parts records zones b n ->Ycw more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
split;[|exact(fun b n In=>Protect b n(Guard b n In))].
unfold YRd in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem Yiwd {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial YhM s ->
YaZ s bs pl rows n bo arr tx log builder ->
YKE X s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YhM,s)=(Some(panSem.Return rv),t) ->YsL X m0 s bs pl rows n bo arr tx log buf ->
exists mid,reached YhM s YR2 mid/\
evaluate(YR2,mid)=(Some(panSem.Return rv),t) /\
YaZ mid bs pl rows n bo arr tx log builder/\
YKE X mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\
(Ypz s ->Ypz mid) /\YsL X m0 mid bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M Root G C Front Prior R Be.
assert(Start:reached YhM s YhM s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Ypz s ->Ypz s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached YhM s(YMU off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(Yiwc X initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);
pose proof(Yiw5 X m0 initial st mid bs pl rows n bo arr tx log buf off Low M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Be)as Bn;clear Be;rename Bn into Be;
assert(E:Ypz s ->Ypz mid)by(
intro Begin;exact(Yg2I initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhM s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty Be)))))).
Qed.

Theorem Yiwe(X:word 64->N->Prop)m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower directory floor:
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
(forall b len,X b len ->YU b len(YE(w_bs w))52) ->YsL X m0 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybo en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Ybo,en)=(None,fin) ->lower<=clock fin ->
YaZ en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
Ywb en(w_ts w)pins ->
YKE X en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YG<=floor ->
YaZ fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YKE X fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\
YsL X m0 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High AwayKey BeEn D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y3P en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YP _ _ C _ _ B)as Cb.
destruct(YeCe b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).

pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybl en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YSB en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y8I en bo arr idx w W
(YNu input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YaZ y bs pl rows n bo arr tx log builder/\Ywb y tx pins/\
YSB y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
YKE X y bs pl rows n bo arr tx log buf cell directory floor/\YsL X m0 y bs pl rows n bo arr tx log buf).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Yiwb X en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|exact(Yivu X m0 en(Yl en)bs pl rows n bo arr tx log buf(FrameId en)BeEn)]. }
assert(Step:YFp YbN b Q YdC).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDG b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLm YdC x Q Cx(fun _=>false)account_scan_writer(YeCf _ x Q Cx _)ltac:(intros q X9;discriminate X9)YdC ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&BeU0).
unfold Yv7 in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(Yiwb X(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&Guard).
assert(BeU:YsL X m0 u bs pl rows n bo arr tx log buf)by exact(Yivu X m0(Yl u)u bs pl rows n bo arr tx log buf(eq_sym(FrameId u))BeU0).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yo4 h parts records zones more rs zs/\
YcM result top directory more rs zs/\Ylr result top bs pl rows n bo arr tx log builder more rs zs/\
YaZ result bs pl rows n bo arr tx log builder/\
YqD result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YER tx cell pins a ->memory result a=memory u a) /\YK0 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNu input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeDs u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDT input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(YeDi u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeFB input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YPW map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)YsO).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[YsO List.In];tauto. }
refine(YeEt start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeFS start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBv x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya7 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
assert(BeR:YsL X m0 result bs pl rows n bo arr tx log buf).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNu input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(Yiw2 X m0 u result h directory parts records zones bs pl rows n bo arr tx log buf v ltac:(change(w2n YG)with 2701132496 in Floor;lia)
Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)AwayKey Run BeU).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
exact(Yiw7 X m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
High BeU D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YPW map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)YsO).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[YsO List.In];tauto. }
refine(Yiw3 X m0 start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before(Ye6X pins Off)Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _ Guard BeU).
intros key Key.
refine(YeFS start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBv x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya7 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye6U u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split;[|exact(Yivu X m0 result(Yl result)bs pl rows n bo arr tx log buf(FrameId result)BeR)].
apply(Yiwb X result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBi h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|]. split;[|intros b0 len0 In;refine(YW6 h parts records zones more rs zs b0 len0(Guard b0 len0 In)_ Progress);destruct BeU as(_&_&_&hx&Hx&Fx&_);unfold Yo in Hx;rewrite(proj1 Dir)in Hx;injection Hx as<-;exact(proj2(proj2(Fx b0 len0 In)))].
exact(YeFT h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkE YbN b Q outer_guard YdC Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm&BeM).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypz mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:YaZ tail bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(Yiwb X(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Ypz tail)by(change(Ypz(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
assert(BeT:YsL X m0 tail bs pl rows n bo arr tx log buf)by exact(Yivu X m0(Yl mid)tail bs pl rows n bo arr tx log buf ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))BeM).
destruct(Yiwd X m0 start tail z bs pl rows n bo arr tx log buf cell directory floor val
Low88 M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun BeT)as(m2&_&Eval2&G2&S2&K2&EI&B2).
pose proof(Ye6K m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(YaZ(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(YaZ(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(Yiwb X m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- apply(Yivu X m0 m2 fin bs pl rows n bo arr tx log buf);[|exact B2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
Qed.
End QQh.

Module QFY.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbO QU Qco.
Import Parameters.
Import QG QQ Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qau QY Qan Qac Qas QaW.
Import alignment.
Import Qbt Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import QcB.
Import ffi.
Import QKd Qjw.




Import QeG QMJ QVP QVI QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1.


Import QWw.

Import QAz QfZ QcF Qwm Qdv QoK QRp QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h QS0 QWd Qjb Qh8 Qvp Qa9 QTs QI5 QGN QZY QC9 QUi QVl QaB Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh Qdu Qbv QdN Qdx QcY ProtectedGlobal Qby Qbk Qf2 QbE QfC Qa1 Qak QbC QaT Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qc6 QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe Qca QeR Qes Qf3 QfL QhZ Qkc QfQ Qcs Qcv Qdy Qj0 QkZ Qbc QgG QkI.
Import Q0z QGu Qhv Qcc Qre QVr QeQ Qwt Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS QuB Qem Qdf QqK Qac QPl Qbo Qay Qdb Qbl Qdq Qev Qdw Qc1 Qlz QoG QgE Qbd QbA Qbb Qcj Qas Qbt Qdc Qnl Qic Qaq QaO Qgm QDi Qb1 Qcl Qbs QaW QaH QgO QaC QbV Qar Qcd QcL QhF QV5 QcM QeW Qa5 QaQ Qq4 QbQ QP2 QQV Qpf QOv QNV Qd7 QnJ QlG QmL QmQ QwD QfT QLx Qrx QnQ QEv QyQ Qoi Qtc Qez QjY QdS Qah Qae Qj5 QdV QbR Qb9 Qf0 Qe9 Qh5 Qkp QWG Q2h QaD Qaw Qag QcD QaP QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco QlC Qml Qmm Qi9 QfK Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb Qb2 QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH Qol Qqe QrN Qm1 Qax Qee QOY Q0A Q07 Q1D Q2s QU9 QQh.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

 
Definition YPq(P X:word 64->N->Prop) (b:word 64) (k:N):=P b k \/X b k.
Lemma Yiwf {F}(s:state 64 F)hp tab segs X records zones:
YcM s hp tab segs records zones ->
(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) ->
(forall b len,YSW s hp tab 20 24 segs b len ->forall c k,X c k ->YU c k b len) ->
YcM s hp tab(YPq segs X)records zones.
Proof.
intros(H&Name&L&B&Index&Lists)Fits Apart.
assert(Wide:forall ks ns ord pos cap,YdE s tab ks ns ord pos 20 24 cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->
Yj s tab 80=Word(n2w cap) ->YvH segs tab 24 ks ns ord cap ->YvH(YPq segs X)tab 24 ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len[Old|In];[exact(Sep b len Old)|].
assert(Piece:forall c k,YtE tab ks ns ord cap 24 c k ->YU b len c k)
by(intros c k Seg;apply(Apart c k);[exists ks,ns,ord,pos,cap;auto 8|exact In]).
unfold YnB;repeat split;apply Piece;unfold YtE;auto 6. }
refine(conj H(conj Name(conj L(conj _(conj _ _))))).
- intros b len[Old|In];[exact(B b len Old)|exact(Fits b len In)].
- destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep)|(Pop&Rows)].
+left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto)))Sep).
+right;split.
*destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&Head) &_).
exists ks,ns,ord,half,pos,next;split;[|auto 12].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto)))Sep).
*refine(YeJf s tab _ _ _ _ Rows);intros v Owned t Agree;exact(Owned t(fun b len a Old Cell=>Agree b len a(or_introl Old)Cell)).
- destruct Lists as[A C D0 E G I];constructor;try assumption.
+intros ad R;destruct(C ad R)as(p&n&P&Q);exists p,n;split;[left;exact P|exact Q].
+intros ad k b len R Z;destruct(D0 ad k b len R Z)as(p&n&P&Q);exists p,n;split;[left;exact P|exact Q].
Qed.

 
Lemma Yiwg(area:word 64->N->Prop)records zones b len:
YeBt records zones b len ->YeBt records(YGu zones(fun _ _=>area))b len.
Proof.
intros(R&Z);split;[exact R|].
intros ad k p n A((q&m&In&Lo&Hi) &_);pose proof(Z ad k q m A In);unfold YU in*;lia.
Qed.
Lemma Yiwh area segs X records zones r:
Yt2 segs records zones r ->
Yt2(YPq segs X)records(YGu zones(fun _ _=>area))r.
Proof.
intros Sep b len Seg;destruct(Sep b len Seg)as((p&n&P&Q) &Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(Yiwg area records zones b len Out)].
Qed.
Lemma Yiwi(area:word 64->N->Prop)segs(X:word 64->N->Prop)records zones b len:
Ycw segs records zones b len ->
Ycw(YPq segs X)records(YGu zones(fun _ _=>area))b len.
Proof.
intros((p&n&P&Q) &Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(Yiwg area records zones b len Out)].
Qed.

 
Theorem Yiwj {F}(X area:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp:
Yo s hp ->(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) ->
(forall b k,X b k ->w2n b+k<=floor \/forall p len,area p len ->YU b k p len) ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
YKE X s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Ptr Fits Clear(h&segs&records&zones&Dir& (old&fresh&Bl&Tx&Gr&Sep) &Ix&Floor&Bound& (A1&A2&A3&A4&A5) &Reads&_&Lists).
pose proof(proj1 Dir)as P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as<-.
assert(Away:forall b k p len,X b k ->Yeo s hp directory segs records zones p len ->YU b k p len).
{ intros b k p len In Piece;destruct(Clear b k In)as[Low|Gap];[left|exact(Gap p len(Reads p len Piece))].
pose proof(YuU s hp directory segs records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor p len Piece);lia. }
exists hp,(YPq segs X),records,(YGu zones(fun _ _=>area)).
split;[|split;[|split;[|split;[|split;[exact Bound|split]]]]].
- apply Yiwf;[exact(YhdC s hp directory segs records zones area Dir Lists)|exact Fits|].
intros p len Piece c k In;exact(Away c k p len In(or_introl Piece)).
- exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]];intros r In;exact(Yiwh area segs X records zones r(Sep r In)).
- intros h xs ys Hh Bx Ty G;destruct(Ix h xs ys Hh Bx Ty G)as(r&R1&R2&R3&R4&R5&R6&R7).
exists r;do 6(split;[assumption|]);exact(Yiwh area segs X records zones r R7).
- destruct Floor as(F1&F2&F3);split;[exact F1|split;[exact F2|]].
intros ad k b len R((q&m&In&Lo&_) &_);pose proof(F3 ad k q m R In);lia.
- unfold YRd;auto 8 using Yiwi.
- intros b k In;split;[exists b,k;split;[right;exact In|split;lia]|split].
+intros ad R;pose proof(Away b k ad 40 In(or_intror(or_introl(conj R eq_refl))));unfold YU in*;lia.
+intros ad j p len R((q&m&Z&Lo&_) & (u&w&Ar&Lu&Hu)).
destruct(Clear b k In)as[Low|Gap];[right;pose proof(proj2(proj2 Floor)ad j q m R Z);lia|].
pose proof(Gap u w Ar);unfold YU in*;lia.
Qed.

 
Definition Yiwk(en:state 64 HostMemory.HostMemory)arr w pl rows n bo buf cell(nib:word 64)directory floor:=
YnX en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor(YhV en) /\
YhV en buf 64/\YbY en(w_ts w) /\
forall world item,YaC en world item ->w2n nib+64<=w2n world/\forall b k,YZ item b k ->w2n b+k<=w2n(w_ts w).
Definition Yiwl(world bs:word 64)item b k:=(b=world/\k=w2n bs-w2n world) \/YZ item b k.



Lemma Yiwm {F}(s:state 64 F)base specs xs r:
List.Forall2(YaR s base)specs xs ->List.In r xs ->exists row,List.In row specs/\YaR s base row r.
Proof.
intros A;induction A as[|row q specs' xs' R Rest IH];intro In;[contradiction|destruct In as[<-|In]].
- exists row;split;[left;reflexivity|exact R].
- destruct(IH In)as(z&I&Z);exists z;split;[right;exact I|exact Z].
Qed.
End QFY.

Module QMF.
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
Import Qkp QN QOn QVK QWZ Qd7 Qty QeH QcL QfT QaR Qaq Qpv Qvo Qxs QM3 QnJ QzO QcM QpL Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee QEv QbA Qww Qb9 Qoi Qdf Qe9 Qhv QkI Qem QlG QwD QmQ Qrx Qcj QFY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaA Qar QbG QAJ QaR QfT QH7 QWT QmQ QXK QWe.

 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiJ(p:word 64)(k:N)(c:word 64)(l:N):=YU c l p k.

Theorem Y1B(b:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor
packet stop msg fence first(p:word 64)k:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Y7 b bs tx msg fence first(fun c l=>owns c l \/(c=p/\l=k)) ->
YdQ b dir(YiJ p k) ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p/\l=k).
Proof.
intros owns(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)
RT(top&ps&rs&zs&Alt&Read&Idx&Lists).
assert(top=hp)by(pose proof(proj1 Alt)as P;unfold Yo in H,P;rewrite H in P;now injection P).
subst top.
pose proof RT as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;specialize(Fits p k(or_intror(conj eq_refl eq_refl))).
split.
2:{ split;[exact RT|split;[intros c l a _ _;reflexivity|]].
intros h r P R N c l d j[E|Buf]Seg.
- destruct E as(-> & ->).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
pose proof(Idx r N R d j Seg)as Gap;unfold YiJ,YU in*;tauto.
- assert(E:r=ix).
{ refine(Ya7 b h hp r ix(YaQ b h r R)
(YaQ b hp ix Ready)_);rewrite Name in N;now injection N. }
subst r;exact(Scratch c l d j Buf Seg). }
pose proof(YKM _ _ _ _ _ _ D)as Mini.
set(X:=fun(c:word 64)l=>c=p/\l=k);set(area:=YiJ p k);set(need:=Ys1 b hp dir).
assert(Pieces:forall c l,Yeo b hp dir parts need zones c l ->YU p k c l).
{ intros c l J;pose proof(Read c l(YGL _ _ _ _ _ _ _ _ _ _ Alt J))as Gap;unfold YiJ,YU in*;tauto. }
assert(Lim:Yhaq b need area)by(intros ad R;exact(Lists ad(R _ _ _ Alt))).
assert(New:YcM b hp dir(YPq parts X)need(YGu zones(fun _ _=>area))).
{ apply Yiwf;[exact(YhdC b hp dir parts need zones area Mini Lim)| |].
- intros c l(-> & ->);lia.
- intros c l Piece d j(-> & ->);exact(Pieces c l(or_introl Piece)). }
assert(Ret:forall c l,Ycw parts records zones c l ->
Ycw(YPq parts X)need(YGu zones(fun _ _=>area))c l).
{ intros c l(C&A&Z);apply Yiwi;split;[exact C|split];intros ad;[intros R;apply A|intros j u v R;apply Z];exact(R _ _ _ D). }
assert(Protected:Ycw(YPq parts X)need(YGu zones(fun _ _=>area))p k).
{ split;[exists p,k;split;[right;split;reflexivity|split;lia]|split].
- intros ad R;pose proof(Pieces ad 40(or_intror(or_introl(conj R eq_refl))));unfold YU in*;lia.
- intros ad j q len R(_& (u&w&Ar&Lu&Hu));unfold area,YiJ,YU in*;lia. }
split;[exact T|exists hp,(YPq parts X),need,(YGu zones(fun _ _=>area)),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l Q;exact(Ret c l(Sep r I c l Q)).
- intros c l Q;exact(Ret c l(Safe c l Q)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Rgap);split;[exact Rd|].
intros c l Q;exact(Ret c l(Rgap c l Q)).
Qed.

Theorem Yiwn(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(p0:word 64)(k0:N):
let retained:=fun p k=>seed p k \/(p=p0/\k=k0)in
88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->
YdQ b dir(YiJ p0 k0) ->
Yxj b dir buf tx(fun p k=>p=p0/\k=k0) ->
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
Ymi t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ym8 bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YJT en dir ->Yps en dir tx ->
Yxj b dir buf tx(YdG(Ydz arr)item) ->Ysh b bs ->
YbY b tx ->named_storage_index_covered b X ->
Ydm b bs tx buf arr msg owns X ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet/\Yjg b hp dir registry regions X/\
YkY registry regions records zones/\
forall p len,retained p len ->
(forall c k,regions c k ->YU p len c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YU p len c k) /\YU p len ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
YsF(fun p k=>YdG(Ydz arr)item p k \/(p=p0/\k=k0))b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhWu b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/retained p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(Yihp b bs tx buf arr msg owns X retained Work))).
refine(conj _(conj _(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R c l Seg.
destruct(Span h r H0 Key R c l Seg)as(U&V0&G0&Gap).
refine(conj U(conj V0(conj G0 _))).
intros p k[Y|Y];[exact(Gap p k Y)|exact(proj2(proj2(proj2(Extra h r H0 Key R c l Seg)))p k Y)]. }
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(Yiho b origin hp registry regions packet X retained Group _) (conj _ Private)).
- intros p len Part.
pose proof(Away p len Part)as Clear.
destruct Part as[Part|[-> ->]].
2:{ destruct Runtime as(h&_&_&_&Pt&_&_&_&Tf&Fm&Mf&Fh&_).
assert(h=hp)by(unfold Yo in A,Pt;rewrite A in Pt;now injection Pt);subst h.
refine(conj Low0(conj Width0(conj _ Clear)));lia. }
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)Clear))).
- refine(Yihn b hp dir registry regions X retained Accounts _).
intros parts0 c k Piece p len[Part|[-> ->]].
+exact(Yihm t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp parts0 c k Piece p len Part).
+destruct Limit0 as(top&ps&rs&zs&Catalog&Limit&_).
refine(Limit c k _).
refine(Ywn b b top hp dir ps parts0 rs zs Catalog _ c k(or_introl Piece)).
intros;reflexivity.
Qed.
End QMF.

Module Qt2.
Import Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QaA QbA QcM QHB QbR QeG Qar QA0 QY QT Qah QcN QbG QZ Qbo9 QQ Qc8d Qaf QJ Q2Y Q4b QBh Qjz QN Qaq Qas QG Qc4k Qaz Qvo Qy6 QvW QtW QsX QaD0 Qee Q20.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Q6f Qc8M Qpf Qpv QrJ QzK Qy4 Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q2i Qa5 Q4b.

Import QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qkj Qvw QMF.

Import Qbd QY QOA Qbb QDA QAB QV4 QN QR8 QboA QaQ Qcj Qdr QBg Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm.
Open Scope N_scope.

 
Definition Yiwo i:=i<=48 \/i=72.
Lemma Yiwp spec:List.In spec block_rows ->Yiwo(record_offset spec).
Proof. unfold Yiwo,block_rows;cbn;intros J;repeat(destruct J as[<-|J];[cbn;lia|]);destruct J. Qed.
Lemma YYf {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(YaR z bs)(block_rows++[YaF])rows ->
(forall r,List.In r rows ->YaB z h r) ->
(forall i,Yiwo i ->Yj sys bs i=Yj z bs i) ->
(forall r,List.In r rows ->Yb8(YZ r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|exact(Yiwp spec J)]|].
destruct(YAU _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))
as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YFJ origin z hp h r q
(YaQ origin hp r R)
(YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YAU _ _ _ Rows YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Field) &_).
change(Yj z bs 72=panSem.Word(Yx q))in Field.
rewrite Slot,Field in Name by(now right);injection Name as Addr.
assert(r=q).
{ refine(YFJ z sys h hp q r
(YaQ z h q(Ready q I))
R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.

 
Definition Y8c(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X:=
exists ws pl msg,
Yfd X origin last hp registry regions packet/\
Yjg last hp dir registry regions X/\
YkY registry regions records zones/\
Yg3 last ws bs pl msg X item/\
X(n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
(forall top,Yo sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last/\be sys=be last/\
Yb8(YnM last hp dir registry regions X)last sys.

Lemma Yiwq sys bs arr item last hp dir origin packet registry regions records zones X:
Yiqa sys bs arr item last hp dir origin packet registry regions records zones X ->
Y8c sys bs arr item last hp dir origin packet registry regions records zones X.
Proof.
intros(ws&pl&msg&A&B&C&D&E&F&_&G);exists ws,pl,msg.
exact(conj A(conj B(conj C(conj D(conj E(conj F G)))))).
Qed.

 
Definition Yiwr(t:S) (arr buf:word 64) (P:word 64->N->Prop)q:=
(forall c len,YZ q c len ->
w2n arr+128<=w2n c/\w2n buf+64<=w2n c/\Yh8 t(YcW(YiJ c len))) /\
Yav P q/\
forall h ix,Yo t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx ix)) ->
YaB t h ix ->Yav(YZ ix)q.

 
Definition YJl(t:S)bs arr(extra:word 64->N->Prop) (Inner:table_instance->Prop) :=
exists(z:S)h rows peers oldOwn oldTx,
Yhz z h oldOwn bs oldTx arr rows peers/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\(forall b k,extra b k ->oldOwn b k) /\
(forall later:word 64,w2n h<=w2n later ->YtA z h bs later rows peers) /\
(forall top,Yo t top ->w2n h<=w2n top) /\
memaddrs t=memaddrs z/\be t=be z/\
(forall i,Yiwo i ->Yj t bs i=Yj z bs i) /\
(forall q,List.In q(rows++peers) ->YaB z h q ->Yb8(YZ q)z t) /\
forall q,List.In q peers ->Yau q=32 ->YaB z h q ->YzM z bs(Yx q) ->Inner q.

 
Definition Yiws(last sys:S)hp dir bs arr buf records zones(X:word 64->N->Prop) :=
exists parts,X buf 64/\YBq last bs X/\YBc last/\
(forall ix,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx ix)) ->
YaB last hp ix ->Yav(fun p len=>p=buf/\len=64)ix) /\
YcM last hp dir parts records zones/\
Y4H last sys dir/\YLj last sys/\Yro last sys/\
(exists st,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx st)) /\
Yau st=60/\Yrt last hp parts records zones st) /\
(forall bound,Yo sys bound ->YE4 sys bs ->Yiqb sys bs bound arr X).

Lemma Yiwt last sys hp dir packet bs arr buf records zones X:
Yiqc last sys hp dir packet bs arr buf records zones X ->
Yiws last sys hp dir bs arr buf records zones X.
Proof.
intros(pl&rows&n&bo&tx&log&cell&floor&stop&msg&fence&first&parts&
((Runtime&_) &_& (Pair&_) &_) & (_&Buf&_&Cover&_) &Cat&Protect&Carry&Origin&Layout&_&Same&Named&Stored).
exists parts;refine(conj Buf(conj Cover(conj Pair(conj _(conj Cat(conj Carry(conj Origin(conj(YhcA last sys bs Layout Same)(conj Named Stored))))))))).
intros ix Key I.
pose proof(proj1 Cat)as H.
destruct Runtime as(h&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_).
unfold Yo in P,H;rewrite H in P;injection P as<-.
exact(proj2(proj2(Protect hp old fresh ix H Bl Tr
(fun r J=>proj1(proj1 Group r(in_or_app _ _ _(or_introl J))))Key I))).
Qed.

Definition Yiwu(t:S)bs arr:=
exists ws item buf last hp dir origin packet registry regions records zones X,
YaC t ws item/\FLOOKUP(globals t)YbA=Some(ValWord buf) /\
YE4 t bs/\
Y8c t bs arr item last hp dir origin packet registry regions records zones X/\
Yiws last t hp dir bs arr buf records zones X/\
(forall top,Yo t top ->YYG t bs top arr(YnM last hp dir registry regions X)) /\
YJl t bs arr(YyV bs item)
(Yiwr t arr buf(YnM last hp dir registry regions X)).

 
Definition YQF(t:S)bs arr:=
exists ws item buf last hp dir origin packet registry regions records zones X,
YaC t ws item/\FLOOKUP(globals t)YbA=Some(ValWord buf) /\
YE4 t bs/\
Y8c t bs arr item last hp dir origin packet registry regions records zones X/\
Yiws last t hp dir bs arr buf records zones X/\
(forall top,Yo t top ->YYG t bs top arr(Yx9 last hp dir registry regions X packet)) /\
YJl t bs arr(YyV bs item)
(Yiwr t arr buf(Yx9 last hp dir registry regions X packet)).

 
Lemma Yiwv(t:S)bs arr(extra more:word 64->N->Prop) (Inner Outer:table_instance->Prop):
(forall b k,more b k ->extra b k) ->(forall q,Inner q ->Outer q) ->
YJl t bs arr extra Inner ->YJl t bs arr more Outer.
Proof.
intros Less Imp(z&h&rows&peers&own&tx&Top&Prefix&More&Inners&Grow&Dom&Byte&Slots&Kept&Each).
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj(fun b k E=>More b k(Less b k E))(conj Inners(conj Grow(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(Imp q(Each q I W R T)).
Qed.

Lemma Yiww(t:S)bs arr:YQF t bs arr ->Yiwu t bs arr.
Proof.
intros(ws&item&buf&last&hp&dir&origin&packet&registry&regions&records&zones&X&Live&Key&Head&Saved&Facts&Clear&Reg).
exists ws,item,buf,last,hp,dir,origin,packet,registry,regions,records,zones,X.
refine(conj Live(conj Key(conj Head(conj Saved(conj Facts(conj _ _)))))).
- intros top H;destruct Saved as(w&p&m&_&Ac&_);exact(Yivj _ _ _ _ _ _ _ _ _ _ _ Ac(Clear top H)).
- refine(Yiwv t bs arr _ _ _ _(fun _ _ J=>J)_ Reg).
intros q(A&B&C);exact(conj A(conj(fun p k c l J Seg=>B p k c l(or_introl J)Seg)C)).
Qed.

 
Lemma Yiwx(s t:S)bs arr extra Inner:
YJl s bs arr extra Inner ->
(forall h,Yo t h ->exists h0,Yo s h0/\w2n h0<=w2n h) ->
memaddrs t=memaddrs s ->be t=be s ->(forall i,Yiwo i ->Yj t bs i=Yj s bs i) ->
(forall(z:S)h rows peers own tx,Yhz z h own bs tx arr rows peers ->
(forall top,Yo s top ->w2n h<=w2n top) ->
forall q,List.In q(rows++peers) ->YaB z h q ->Yb8(YZ q)s t) ->
YJl t bs arr extra Inner.
Proof.
intros(z&h&rows&peers&own&tx&Top&Prefix&More&Inners&Grow&Dom&Byte&Slots&Kept&Each)Move D B Same Step.
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj More(conj Inners(conj _(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _(conj _ Each))))))))).
- intros top P;destruct(Move top P)as(h0&P0&Le);exact(N.le_trans _ _ _(Grow h0 P0)Le).
- intros i Small;exact(eq_trans(Same i Small)(Slots i Small)).
- intros q I R c len a Seg W;exact(eq_trans(Step z h rows peers own tx Top Grow q I R c len a Seg W)(Kept q I R c len a Seg W)).
Qed.
End Qt2.

Module QIr.
Import QSj QV4 QzK QRV Q20 QK1 QcmZ QEJ QO3 Qcj QfT QAJ QDJ Q8a Qsl QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QAB QhV QvL QIP QaR.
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
Import QMh Qbi QQb QOw QgE.


Import Q3c QfJ Qb9 Qt2 Q20 Qsl Qv3.
 
Definition Yiwy(sys:S)bs arr prev hp registry regions P:=
exists last dir origin packet records zones X,
Y8c sys bs arr prev last hp dir origin packet registry regions records zones X/\
P=YnM last hp dir registry regions X/\
forall top,Yo sys top ->YYG sys bs top arr(Yx9 last hp dir registry regions X packet).

Definition Yiwz(sys:S)bs arr buf v prev(Inner:table_instance->Prop)hp registry regions P:=
FLOOKUP(globals sys)YbA=Some(ValWord buf) /\
(forall top,Yo sys top ->exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) /\YaB sys top ix) /\
Yiwy sys bs arr prev hp registry regions P/\
YaC sys v prev/\
YJl sys bs arr(YyV bs prev)Inner/\
(forall q,Inner q ->Yiwr sys arr buf P q/\
forall tx,(forall h,Yo sys h ->w2n h<=w2n tx) ->target_clear sys bs tx arr q) /\
YBc sys/\
Yivn sys bs arr buf/\
forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->Yav(YZ ix)prev.

Theorem Yix0(sys:S)bs arr buf:
YQF sys bs arr ->FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
exists v prev Inner hp registry regions P,Yiwz sys bs arr buf v prev Inner hp registry regions P.
Proof.
intros(v&prev&buf0&last&hp&dir&origin&packet&registry&regions&records&zones&X&
Live&Key&Header&Saved&Facts&Clear&Reg)B.
rewrite B in Key;injection Key as<-.
pose proof Reg as(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each).
set(Inner:=fun q=>List.In q prior/\Yau q=32/\YaB z h0 q/\YzM z bs(Yx q)).
exists v,prev,Inner,hp,registry,regions,(YnM last hp dir registry regions X).
split;[exact B|split].
{ intros top Ptr;destruct Facts as(parts&_&_&_&_&_&_&_&_&_&Storage).
destruct(Storage top Ptr Header)as(ix&Nm&_&R&_);exists ix;auto. }
split.
{ exists last,dir,origin,packet,records,zones,X;exact(conj Saved(conj eq_refl Clear)). }
split;[exact Live|split].
- exists z,h0,previous,prior,oldOwn,oldTx.
refine(conj Top(conj Prefix(conj More(conj Prior(conj Floor(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(conj I(conj W(conj R T))).
- split.
+intros q(I&W&R&T);split.
*destruct(Each q I W R T)as(Pos&Apart&Other).
refine(conj Pos(conj _ Other)).
intros p l c k Part Seg;exact(Apart p l c k(or_introl Part)Seg).
*intros tx Limit.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_).
pose proof(YYf z sys bs tx h0 previous Rows Ready Slots
(fun r J=>Kept r(in_or_app _ _ _(or_introl J))(Ready r J)))as Seed.
pose proof Live as(h&H&_).
exact(YSl z sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Prefix Live More
(N.le_trans _ _ _(Floor h H)(Limit h H))Seed I R).
+split.
{ destruct Facts as(parts&_&_&Pair&_&_&_&Ac&St&_).
exact(Yf1G last sys Ac St Pair). }
split.
{ intros h ix H Name Ready.
destruct Facts as(parts&_&_&_&Buf&Cat&_&_&St&_&Storage).
destruct(Storage h H Header)as(st&K&_&Good&Clear0&Low&_).
assert(ix=st).
{ refine(Ya7 sys h h ix st(YaQ sys h ix Ready)
(YaQ sys h st Good)_);rewrite Name in K;now injection K. }
subst st;refine(conj Clear0(conj Low _)).
destruct(St h ix H Name Ready)as(top&Pt&Nm&R).
pose proof(proj1 Cat)as P;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as<-.
exact(Buf ix Nm R). }
intros h ix H Name Ready.
destruct Facts as(parts&_&_&_&_&_&_&_&_&_&Storage).
destruct(Storage h H Header)as(st&K&_&Good& (_&_& (w&item&Other&Gap) &_) &_).
destruct(live_cache_unique sys v prev w item Live Other)as(_& ->).
assert(ix=st).
{ refine(Ya7 sys h h ix st(YaQ sys h ix Ready)
(YaQ sys h st Good)_);rewrite Name in K;now injection K. }
subst ix;intros p k c l Seg Part;destruct(Gap c l p k Part Seg);[now right|now left].
Qed.

Definition YIO(Inner:table_instance->Prop)c l:=
exists q,Inner q/\YZ q c l.

 
Lemma Yix1(s t:S)h:
Yo s h ->
(exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\YaB s h ix) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall p,FLOOKUP(globals s)(Yag true)=Some(ValWord p) ->YRa s t p) ->
Yro s t.
Proof.
intros Ptr(ix&Name&R)Key Keep top q P N Q.
rewrite Key,Name in N;injection N as Eq.
pose proof(YFJ s t h top ix q
(YaQ s h ix R)(YaQ t top q Q)(eq_sym Eq)(Keep _ Name))as E.
subst q;exists h;auto.
Qed.
End QIr.

Module Qcmp.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qpf QOv QNV Qd7 QbA QcL.


Import QnJ QlG QmL QmQ QwD QfT.

Import QLx Qrx QnQ QEv QyQ.

Import Qoi QH7 QQ.


Import QTu Qa5 Q2o.

 
Definition Y8d(s t:S)dir:=
exists hp ps rs zs ix,
YcM s hp dir ps rs zs/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) /\
YaB s hp ix/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\
forall c l,Yeo s hp dir ps rs zs c l \/YZ ix c l ->
forall a,YB c l a ->memory t a=memory s a.

Lemma Yix2(s t:S)dir tx top:
Y8d s t dir ->
mapped s ->Yo t top ->(forall hp,Yo s hp ->w2n hp<=w2n tx) ->
w2n tx<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
YLj s t/\
forall area,Yh8 s(YcW area) ->YdQ t dir(YcW area tx).
Proof.
intros(hp&ps&rs&zs&ix&D&Name&Ready&A&I&Keep)M Ptr Limit Post Dom Byte.
pose proof(Limit hp(proj1 D))as End.
assert(Grow:w2n hp<=w2n top)by lia.
split.
- intros h r P R N.
assert(New:YaB t top ix).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes ix)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
rewrite I,Name in N;injection N as Same.
pose proof(Ya7 t top h ix r(YaQ t top ix New)
(YaQ t h r R)Same)as E;subst r.
exists hp;exact(conj(proj1 D)(conj Ready Name)).
- intros area Seed.
destruct(Yiph s t dir _ hp top ps rs zs ix(Seed hp dir(proj1 D)(proj1(proj2 D)))
D Name Ready M Ptr Grow Dom Byte A I Keep)as(h&p&r&z&Cat&Read&Idx&Lists).
assert(Ext:forall b k,YcW area hp b k ->YcW area tx b k).
{ intros b k(B&G);split;[lia|exact G]. }
exists h,p,r,z;refine(conj Cat(conj _(conj _ _))).
+intros b k J;exact(Ext b k(Read b k J)).
+intros q N R b k J;exact(Ext b k(Idx q N R b k J)).
+intros ad J k;exact(YDM t _ _ ad _ _ Ext(Lists ad J k)).
Qed.

Import Qcc Qic Qkj Qd7 Qaz.

 
Definition Yix3(s:S)dir c l:=
forall hp ps rs zs index,YcM s hp dir ps rs zs ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->
Yeo s hp dir ps rs zs c l \/YZ index c l.

Lemma Yix4(s:S)dir hp ps rs zs index c l:
YcM s hp dir ps rs zs ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->
Yeo s hp dir ps(Ys1 s hp dir)zs c l \/YZ index c l ->
Yix3 s dir c l.
Proof.
intros D Name Ready Piece top p r z ix Cat N R.
pose proof(proj1 D)as H;pose proof(proj1 Cat)as T;unfold Yo in H,T;rewrite H in T;injection T as<-.
destruct Piece as[J|J].
- left;exact(YGL _ _ _ _ _ _ _ _ _ _ Cat J).
- right;assert(index=ix).
{ refine(Ya7 s hp hp index ix(YaQ s hp index Ready)
(YaQ s hp ix R)_);rewrite Name in N;now injection N. }
now subst ix.
Qed.

Lemma Yix5(s t:S)bo arr pl rows n bs cell dir:
YbP s bo arr pl rows n bs cell ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
Yb8(Yix3 s dir)s t ->
w2n(YE bs)+52<=w2n dir/\Y8d s t dir.
Proof.
intros(_&_& (h&log&buf&items&ix&H&_&_&_&_&_&_&_&_&_&N&_&_&R&_) &
hp&directory&ps&rs&zs&kb&low&D&_& (Floor&_) & (Bound&_) &_&Key&_)Name A I Keep.
pose proof(proj1 D)as P;unfold Yo in H,P;rewrite P in H;injection H as<-.
pose proof(proj1(proj2 D))as Tab;rewrite Name in Tab;injection Tab as<-.
split;[lia|].
exists hp,ps,(Ys1 s hp dir),zs,ix.
refine(conj(YKM _ _ _ _ _ _ D)(conj N(conj R(conj A(conj I _))))).
intros c l Piece a In;exact(Keep c l a(Yix4 _ _ _ _ _ _ _ _ _ D N R Piece)In).
Qed.
End Qcmp.

Module Qcmq.
Import Q6f Q2i Qcga QMh QfT QAJ QDJ Q8a Qsl QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QAB QhV QvL QIP QaR.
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


Import Qcgb Qch7 Qch8 QchA QK1 Qch9 Qdf Qww Qjz Qx5 QzK Qvo QqK.


Import QIr QPE Qt2 QRV Q20 QfJ Qcmp.

 

Lemma Yix6(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
v prev hp0 registry oldRegions P initialX(Q:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yiwy sys bs arr prev hp0 registry oldRegions P ->
YaC sys v prev ->
(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall c l,Q c l ->forall p k,P p k ->YU c l p k) ->
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->
memaddrs b=memaddrs sys ->be b=be sys ->Yb8 P sys b ->
w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
YX8(YBt P)initialX hp0 hp packet/\
YkY registry oldRegions records zones/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet/\Yjg b hp dir registry regions initialX/\
YkY registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymw tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix).
Proof.
intros owns(last&oldDir&prior&oldPacket&records0&zones0&oldX&
(ws&pl0&msg0&Old&Accounts&_&_&_&Name&Grow&Dom0&Byte0&Keep0) & -> &Clear)
Live Limit Apart DirName Dom1 Byte1 Keep1 Room Size
(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&E&F1&G&H&J&K&M&N1&O&Q1&R&T&V&W&
(Heat&Reserve&Private&Named) &IX).
rewrite DirName in Name;injection Name as<-.
pose proof Live as(top&Ptr0&_).
pose proof(Grow top Ptr0)as Low;pose proof(Limit top Ptr0)as End.
destruct(Clear top Ptr0)as(Spans&_& (w&item&Other&Gap) &_).
destruct(live_cache_unique sys v prev w item Live Other)as(_& ->).
assert(Earlier:forall p k,YiqM registry oldRegions p k ->
Ymw tx prev p k/\(forall c l,Q c l ->YU c l p k)).
{ intros p k Seg.
assert(Seg0:YnM last hp0 dir registry oldRegions oldX p k)by(left;exact Seg).
specialize(Spans p k(or_introl Seg0));destruct Spans as(L&S0&U).
split;[|intros c l Part;exact(Apart c l Part p k Seg0)].
unfold Ymw;split;[lia|split;[lia|split;[lia|]]].
intros c l Part;destruct(Gap c l p k Part(or_introl Seg0));[now right|now left]. }
assert(Cells:forall a,YiqK registry oldRegions a ->memory b a=memory last a).
{ intros a Cell;destruct(YiqN _ _ _ Cell)as(p&k&J0&In).
exact(eq_trans(Keep1 p k a(or_introl J0)In)(Keep0 p k a(or_introl J0)In)). }
pose proof(eq_trans Dom1 Dom0)as Dom;pose proof(eq_trans Byte1 Byte0)as Byte.
assert(Dir:forall c k,YSW last hp0 dir 20 24(YuZ registry oldRegions oldX)c k ->
forall a,YB c k a ->memory b a=memory last a).
{ intros c k J0 a In;exact(eq_trans(Keep1 c k a(or_intror J0)In)(Keep0 c k a(or_intror J0)In)). }

split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
destruct Runtime as(h&os&fs&wm&Ptr&Align&Bound&_&Tx&Fence&_&_&_&_&_&_&_&_&_&Span).
assert(h=hp)by(unfold Yo in A,Ptr;rewrite A in Ptr;now injection Ptr);subst h.
destruct(Span packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))as(_&_&Top).
assert(New:w2n hp0<=w2n packet)by lia.
assert(Fit:w2n packet+96<=w2n hp)by lia.
exists b,registry,(YzA oldRegions packet).
refine(conj _(conj _(conj _ _))).
- exact(YiqL last b hp0 hp registry oldRegions oldPacket packet initialX
(conj(proj1(proj1 Old))(proj2 Old))New Fit A Align Bound Dom Byte Cells
(YiqR prior last oldX hp0 hp registry oldRegions oldPacket packet initialX dir Old Reserve)).
- exact(YiqT last b hp0 hp dir registry oldRegions oldX packet initialX Accounts Reserve New Fit Dom Byte(proj1(proj2 B))Dir).
- refine(YiqS prior last oldX hp0 registry oldRegions oldPacket packet records zones records zones Old Private _ _ _).
+intros;now left.
+intros;now left.
+destruct(proj2(proj1 Heat))as(Record&List);split.
*intros ad I;specialize(Record ad I);unfold YU in*;lia.
*intros ad i p len I L;specialize(List ad i p len I L);unfold YU in*;lia.
- split.
+intros c k[(Old0&Ne)|Packet];[right;exact(Earlier c k(or_introl(conj Old0 Ne)))|now left].
+intros ad r I;split.
*intros c k Seg;apply Earlier;right;exists ad,r;exact(conj I(or_intror Seg)).
*apply Earlier;right;exists ad,r;exact(conj I(or_introl(conj eq_refl eq_refl))).
Qed.
End Qcmq.

Module Qcmr.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qpf QOv QNV Qd7 QbA QcL.


Import QnJ QlG QmL QmQ QwD QfT.

Import QLx Qrx QnQ QEv QyQ.


Import Qoi Qq8 QzO QcTT QcZ3 QpL.

 
Lemma Yix7(sys s b:S)dir tx top index old prev:
Yl b=Yl s ->Yo b top ->
FLOOKUP(globals b)(Yag false)=Some(ValWord(Yx index)) ->
YaB b top index ->
YdQ s dir(YcW(YhV sys)tx) ->
YaC sys old prev ->
(forall w q,YaC s w q ->YpA tx prev q) ->
YlK s dir/\Yps s dir tx.
Proof.
intros Frame Ptr Name Ready Area Old Step.
change(Yo(Yl b)top)in Ptr.
change(FLOOKUP(globals(Yl b))(Yag false)=Some(ValWord(Yx index)))in Name.
change(YaB(Yl b)top index)in Ready.
rewrite Frame in Ptr,Name,Ready.
change(Yo s top)in Ptr.
pose proof Area as(h&ps&rs&zs&D&Read&Idx&Lists).
pose proof(proj1 D)as Hp;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YhdC s h dir ps rs zs _ D Lists)as Zones.
split;split.
- exists h,ps,rs,zs,index;refine(conj D(conj Name(conj Ready _))).
intros v q Live p k[J|J].
+pose proof(Ync s h dir ps rs zs D p k J)as(Low&Width&_).
destruct(Read p k J)as(End&Gap).
exact(Step v q Live p k Low ltac:(lia)End(Gap old prev Old)).
+change(YaB s h index)in Ready.
pose proof(YIt s h index p k(YaQ s h index Ready)J)as(Low&Width&_).
pose proof(proj1 Ready)as Base;unfold sourceBase in Base.
destruct(Idx index Name Ready p k J)as(End&Gap).
exact(Step v q Live p k ltac:(lia)ltac:(lia)End(Gap old prev Old)).
- exists h,ps,rs,(YicV(YGu zs(fun _ _=>YcW(YhV sys)tx))).
split;[exact(YicW s h dir ps rs _ Zones)|].
intros v q Live c k Seg ad j p n Known[[Z(a&len& (Bound&Gap) &Lo&Hi)]Size].
destruct Zones as(_&_&_&Bounds&_& [_ _ Cov _ _ _]).
destruct(Cov ad j p n Known(conj Z(ex_intro _ a(ex_intro _ len(conj(conj Bound Gap) (conj Lo Hi))))))as(x&m&R&L&U).
destruct(Bounds x m R)as(Low&_).
refine(Step v q Live p n ltac:(lia)Size ltac:(lia)_ c k Seg).
intros y l J;destruct(Gap old prev Old y l J);unfold YU;lia.
- exact(YiOs s dir tx _ Area).
- exists h,ps,rs,(YGu zs(fun _ _=>YcW(YhV sys)tx)).
split;[exact Zones|].
intros ad j p n Known[_(a&len& (Bound&_) &Lo&Hi)];left;lia.
Qed.
End Qcmr.

Module Qcms.
Import QfT QAJ QDJ Q8a Qsl QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QAB QhV QvL QIP QaR.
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
Import QMh Qv3 QfJ Qbi QQb Qsl QOw QgE Qt2.

Theorem Yix8(sys build mid s:S)bs tx arr next sources w prev Inner:
YaC sys w prev ->YJl sys bs arr(YyV bs prev)Inner ->(exists h,Yo sys h/\w2n h<=w2n tx) ->
memaddrs s=memaddrs sys ->be s=be sys ->
w2n bs+72<=w2n arr ->
YiP5 build mid bs ->YqQ mid s bs tx sources ->
mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->Yb8(YZ q)sys s) ->Yihz s bs tx arr next.
Proof.
intros Live(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each)
(hp&Ptr&Bound)Same Endian Order StableB St MarkStep Cache FromSys Carry.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&_&Bounds&_).
pose proof(w2n_lt arr)as Cap.
pose proof(w2n_lt h0)as CapTop.
pose proof(YYf z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
pose proof(YiP8 build mid s bs StableB
(YiPA mid s bs tx sources ltac:(lia)St))as Snapshot.
pose proof(Yci z build s bs tx
(Yci z sys build bs tx Seed FromSys)(conj Snapshot MarkStep))as Whole.
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YAU _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))
as(br&Ib& (_&Field) &_).
pose proof(proj1(proj1 Whole spec J z h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl)))as Final.
pose proof(N.le_trans _ _ _(Floor hp Ptr)Bound)as End.
specialize(Prior tx End).
pose proof(YSl z sys h0 oldOwn bs oldTx arr previous prior tx w prev)as GuardAll.
assert(Guard:forall q,List.In q prior ->YaB z h0 q ->target_clear sys bs tx arr q).
{ intros q I R;exact(GuardAll q Top Prefix Live More End Seed I R). }
exists z,h0,previous,prior,oldTx,oldOwn.
refine(conj Top(conj Prefix(conj End(conj Prior(conj(eq_trans Final(eq_sym Field))
(conj(eq_trans Same Dom)
(conj(eq_trans Endian Byte)(conj _(conj _(conj _ _)))))))))).
- intros outer I Name.
exact(proj2(proj1 Whole spec J z h0 outer(Ready outer I)Name(fun _ _ _ _ _=>eq_refl))).
- intros q I Width ReadyQ Target b k a Seg Cell.
exact(eq_trans(Carry q(Each q I Width ReadyQ Target) (Guard q I ReadyQ)b k a Seg Cell)
(Kept q(in_or_app _ _ _(or_intror I))ReadyQ b k a Seg Cell)).
- intros q I R b k c len High Seg.
pose proof R as(Base&_&Stride&Contents).
destruct(Yha z h0 _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|right;lia].
destruct(Guard q I R)as(_&_& (w0&prev0&Live0&Away) &_).
destruct(Cache w0 prev0 Live0)as(item&Step&FromMid).
enough(Clear:YU c len b k)by(destruct Clear as[C|C];[now right|now left]).
refine(Step c len Beg ltac:(lia)ltac:(lia)_ b k(FromMid b k High Early)).
intros p l Piece;destruct(Away p l c len Piece Seg)as[C|C];[now right|now left].
- intros h old O D r I b k Seg;destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6z z s bs tx h0 previous Rows Ready Whole h old O D r I b k Seg Early).
Qed.

Theorem Yix9(sys build mid s:S)bs tx arr next sources w prev Inner:
YaC sys w prev ->YJl sys bs arr(YyV bs prev)Inner ->Yo sys tx ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_merge_tx_into_block)s ->
w2n bs+72<=w2n arr ->
YiP5 build mid bs ->YqQ mid s bs tx sources ->
mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->Yb8(YZ q)sys s) ->Yihz s bs tx arr next.
Proof.
intros L R H P.
exact(Yix8 sys build mid s bs tx arr next sources w prev Inner L R
(ex_intro _ tx(conj H(N.le_refl _))) (YbD _ _ _ _ P)
(QQb.reached_byte_order _ _ _ _ P)).
Qed.

Theorem YZR(sys build:S)bs tx arr extra Inner:
YJl sys bs arr extra Inner ->w2n arr+128<=w2n tx ->
account_snapshot sys build bs tx ->Ye0 build bs arr.
Proof.
intros(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each)
Order FromSys hp old Table Fresh r I b k Seg.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(YYf z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
- destruct(Y6z z build bs tx h0 previous Rows Ready
(Yci z sys build bs tx Seed FromSys)hp old Table Fresh r I b k Seg Early)
as(q&Q&Piece).
exact(Gap q(in_or_app _ _ _(or_introl Q))_ _ b k(conj eq_refl eq_refl)Piece).
- left;unfold Yc6;lia.
Qed.
End Qcms.

Module QT5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbl Qp8 QJ Qaf QT QN Qaa QaCo Qq2 QaCp Qax QG Qau QQ Qam Qbo Qac QaL Qgq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfs QaNR QpM QahY Qa9 QeL Qan QcB Qah ProtectedGlobal QpH QaRU QqF QU QaRV.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Import Qgx QbV Qbk QaT.

Import QbO.
Definition YixA(p:prog 64):=match p with
|panLang.Call _ f[]=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Example receipt_output_cut:
forallb(cut_entry YhT YixA Yu5)(functions guestAst)=true/\
Ye7 YhT YixA Yu5 QG.entry_call=true/\
Ye7 YhT YixA Yu5 Ybo=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YRO {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start Ybo s ->
exists out,reached QG.entry_call start Yas out/\reached Yas out Ybo s.
Proof.
intros C At;destruct receipt_output_cut as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Allowed Bad At)as(q&out&Mark&Root&Tail).
pose proof(Yc5 YhT _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End QT5.

Module QVV.
Import QS3 QTg QWy QUn QVU Qkj QBg.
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

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem YixB input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let cut:=Ydz arr in
let wanted:=YgS pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Yihb cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK scan u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
forall reserve X,
YsF reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm scan bs tx buf arr msg owns X ->
Yic scan hp0 sources X ->
Y7 scan bs tx msg fence first(fun b n=>owns b n \/YdB sources b n) ->
(forall p k,YdB sources p k ->w2n fence<=w2n p) ->
Y3W cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcG bentry bs ->YcG scan bs) ->
Yod bentry bs bo arr tx buf wlo scan ->
(forall a,YB tx 72 a ->memory scan a=memory bentry a) ->
Yby scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybz scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->
(forall p k,watched p k ->X p k) ->
(forall item,Yg3 scan ws bs pl cut X item ->
YihR scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->
Yb8 watched scan final.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit Inc Context.
pose proof(YiPE scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4b scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihi scan bs tx msg fence first bo buf dir owns(YdB sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhd1 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybz scan msg ->Yms scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5i scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:Yihb cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLB scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YGS scan scan tx wanted eq_refl)(YTT scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply YiPv;lia).
pose proof(Yihf cut input ctxt s0 k sys scan last scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Time Run Cut)as Done.
destruct Done as(((_&_&_&_&_&_&_& (_&_&Keep) &_) &_) &_).
intros p len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Keep p len a J C)).
Qed.
End QVV.

Module QXX.
Import Qcaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz QiD Qn6 Qbj Qaq Qas Qkj Qaxk Qad Qcj.
Open Scope N_scope.
Import alignment.

Import QboQ Qc95 QGO Qcb4.

Import QcbB Qcb7 Qfn Q1X QaR.

Import QS3 QAJ Qboy Qsl QpL QcM Qpf QaH QSA.
Import HostMemory.

Lemma YixC(sys b mid:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop cut ws item X q c len:
let single:=fun p k=>p=c/\k=len in
target_clear sys bs tx arr q ->YZ q c len ->
w2n buf+64<=w2n c ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->
Yxj mid dir buf tx single ->
(forall w prev,YaC sys w prev ->YpA tx prev item) ->
Yg3 mid ws bs pl cut X item ->
forall Y actual,Yg3 mid ws bs pl cut Y actual ->
YihR mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop actual single.
Proof.
intros single(Span&_& (w&prev&Live&Sep) &_)Seg Low
((Rt&hp&parts&records&zones&old&fresh&ix&
H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX) &Wide&_&Kai)
Window Move(_&_& (_&Slot) &_&_& (h&Ready) &_)Y actual
(_&_& (_&Slot') &_&_& (top&Now) &_).
assert(actual=item).
{ apply(Ya7 mid top h actual item(YaQ mid top actual Now)
(YaQ mid h item Ready));rewrite Slot in Slot';now injection Slot'. }
subst actual.
destruct(Span c len Seg)as(Base&Width&End).
split;[split|split;[|split]].
- exact(Yej mid bs tx msg fence first _ _ Wide(fun _ _ A=>or_intror A)).
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat _)IX);intros p k[-> ->];exact Protect.
- intros flag a r Ptr Named Good p k z l S Z;destruct flag.
+destruct(proj2(proj2(proj2(Window a r Ptr Named Good z l Z)))p k S);[now right|now left].
+exact(Kai a r Ptr Good Named p k z l(or_introl S)Z).
- intros p k z l[-> ->]Z.
destruct Wide as(hp0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj1(Bounds c len(or_intror(conj eq_refl eq_refl))))as Base88.
refine(Move w prev Live c len ltac:(lia)ltac:(lia)End _ z l Z).
intros x m X0;destruct(Sep x m c len X0 Seg);[now right|now left].
- intros p k[-> ->];auto.
Qed.
End QXX.

Module QOP.
Import QVV QXX Qsl QpL QAJ QSA Qkj Qdr QBg QDA Qw7 QY QZ Qaq QM3.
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
Import QaA Qir QcM Qpf Qw7 QbV QeG Qar QhV QT Qah QU QbG QsF Qan QI1 Qg6 QfH QxP QMg Qd5 Qa8 QmF QcB Qai Qaf QJ Qcd Qac Qq8 Qfy QDJ Qs9 QzO QGv QuM QAb QAB QWy QBE Qaa QN Qaq Qas QG Qaz Qvo Qy6 QvW QtW QfP QsX Qco QbO Qad Qd0 QIP QBU Qy4 QA0 QxF QHo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YixD input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop)q(c:word 64) (len:N):
let single:=fun p k=>p=c/\k=len in
let retained:=fun p k=>seed p k \/single p k in
let reserve:=fun p k=>YdG(Ydz arr)item p k \/single p k in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YF2 item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
let High:=YdG(Ydz arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo en ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
target_clear sys bs tx arr q ->YZ q c len ->w2n buf+64<=w2n c ->
(forall w prev,YaC sys w prev ->YpA tx prev item) ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->
Yb8 single b final.
Proof.
intros single retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words Clear Seg LowC Move Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeCd b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
destruct(history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&
X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&Use);
destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,YdB sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Yre tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
assert(Kept:Yb8 single mid final).
{ refine(YixB input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo single
D RootSys(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Site))U P Key reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia)Name Exit(fun p k J=>Ext p k(or_intror J))_).
refine(YixC sys b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydz arr)ws item High q c len Clear Seg LowC(Transport c len LowC Seed)_ Move MidData X).
intros h ix Pt Nm Good p k J.
destruct(proj1(proj2 RegX)h ix Pt Nm Good p k J)as(Low0&Hi0&Buf0&Gap).
exact(conj Low0(conj Hi0(conj Buf0(fun a l Z=>Gap a l(or_intror Z))))). }
intros p k a J Cell.
exact(eq_trans(Kept p k a J Cell)(proj1(proj2(proj2(Transport c len LowC Seed)))p k a J Cell)).
Qed.
End QOP.

Module QYS.
Import QfT QmQ QaR Qaq Qpv Qvo Qxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
End QYS.

Module QMj.
Import QYS QfT QPE Qaq Qpv Qvo Qxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QYH QYI Qy6 QzK Qa5 QEJ QtW Qcj.

 
End QMj.

Module QWA.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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

Import QaA Qpf QbV QeG Qar QA0 QhV QT QU QbG QsF Qan QI1 Qg6 QfH QxP Qy4 Qd5 Qa8 QmF QcB Qai Qcd Qq8 Qfy QQU QQR QuM QAB QBE QHo QN QG Qaz QvW QxF QfP QsX Qco QbO Qd0 QYS QfT QPE Qaq Qpv Qvo Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee QYH QYI Qy6 QzK Qa5 QEJ QtW Qcj QMj QlG QMF.
Open Scope N_scope.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YixE(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(p0:word 64)(k0:N):
let retained:=fun p k=>seed p k \/(p=p0/\k=k0)in
88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->
YdQ b dir(YiJ p0 k0) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->YU p0 k0 c k) ->
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
Ymi t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ym8 bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YJT en dir ->Yps en dir tx ->
YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpA tx i q) ->
Yj8 b bs tx buf arr ->YBc b ->
Yro sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev) ->
YbY b tx ->named_storage_index_covered b X ->
Ydm b bs tx buf arr msg owns X ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet/\Yjg b hp dir registry regions X/\
YkY registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymw tx prev c k/\YU p0 k0 c k)) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k/\YU p0 k0 c k) /\Ymw tx prev ad 24/\YU p0 k0 ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
YsF(fun p k=>YdG(Ydz arr)item p k \/(p=p0/\k=k0))b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 End0 Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(Yihs sys b bs tx msg fence first owns buf arr dir
(YdG(Ydz arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(Yha _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
assert(Extra:Yxj b dir buf tx(fun p k=>p=p0/\k=k0)).
{ refine(proj1(Yihs sys b bs tx msg fence first owns buf arr dir
(fun p k=>p=p0/\k=k0) (proj1 Input)Prot Pair Origin Limit _)).
intros h ix H N R;split;[exact(proj1(Old h ix H N R))|].
intros p k c len([-> ->] &_)Part;pose proof(End0 h ix H N R c len Part)as G;unfold YU in*;tauto. }
refine(Yiwn t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws p0 k0 Low0 Width0 Bound0 Limit0 Extra
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
assert(Clear:forall c k,Ymw tx prev c k ->YU p0 k0 c k ->YU p len c k).
{ intros c k Er Gap;destruct Part as[Part|[-> ->]];[|exact Gap].
exact(Yiht t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part c k Er). }
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|(Pre&Gap)];[|exact(Clear c k Pre Gap)].
destruct Part as[Part|[-> ->]];[|left;lia].
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange&RecordGap).
split;[intros c k Z;exact(Clear c k(proj1(Segs c k Z))(proj2(Segs c k Z)))|exact(Clear ad 24 RecordRange RecordGap)].
Qed.

Theorem YixF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX q0(p0:word 64)(k0:N):
let single:=fun p k=>p=p0/\k=k0 in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YsX(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpA tx i q) ->
YBc b ->
Yro sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev) ->
YbY b tx ->named_storage_index_covered b initialX ->
Ydm b bs tx buf arr msg owns initialX ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet/\Yjg b hp dir registry regions initialX/\
YkY registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymw tx prev c k/\YU p0 k0 c k)) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k/\YU p0 k0 c k) /\Ymw tx prev ad 24/\YU p0 k0 ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
let High:=YdG(Ydz arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo en ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
target_clear sys bs tx arr q0 ->YZ q0 p0 k0 ->w2n buf+64<=w2n p0 ->
YdQ b dir(YiJ p0 k0) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->YU p0 k0 c k) ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p0 k0 single ->
Yb8 single b final.
Proof.
intros single owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC Limit0 End0 Carry.
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(proj1 Clear p0 k0 Seg)as(LowP&WidthP&BoundP).
refine(YixD input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed q0 p0 k0
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC(fun w r R0=>Move w r ws item R0 LiveEntry)Carry).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(YixE sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws p0 k0 ltac:(lia)WidthP BoundP Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input).
Qed.
End QWA.

Module QUB.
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
Import Qkp QN QOn QVK QWZ Qd7 Qty QeH QcL QfT QaR Qaq Qpv Qvo Qxs QM3 QnJ QzO QcM QpL Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee QEv QbA Qww Qb9 Qoi Qdf Qe9 Qhv QkI Qem QlG QwD QmQ Qrx Qcj QFY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaA Qar QbG QAJ QaR QfT QH7 QWT QmQ QXK QWe.

 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QMF QS3 QVV QXX QnQ QyQ Qae QVM QOK Qpf QaQ Qsl QSA Qbb QaI Qkj.

Definition Yqk(Q:word 64->N->Prop)(c:word 64)(l:N):=forall p k,Q p k ->YiJ p k c l.

Lemma YixG(p:word 64)k b len:
YwH(YiJ p k)b len ->YiJ p k b len.
Proof. intros(q&n&G&Lo&Hi);unfold YiJ,YU in*;lia. Qed.

 
Theorem YEk {F}(s:state 64 F)hp dir ps rs zs(Q:word 64->N->Prop):
YcM s hp dir ps rs zs ->
(forall p k,Q p k ->YdQ s dir(YiJ p k)) ->
YdQ s dir(Yqk Q).
Proof.
intros Cat Each.
assert(Heap:forall top ps' rs' zs',YcM s top dir ps' rs' zs' ->top=hp).
{ intros top a b c C;pose proof(proj1 C)as P;pose proof(proj1 Cat)as P0;unfold Yo in P,P0;rewrite P0 in P;now injection P. }
exists hp,ps,(Ys1 s hp dir),zs.
split;[exact(YKM _ _ _ _ _ _ Cat)|split;[|split]].
- intros b len J p k I;destruct(Each p k I)as(top&a&b' &c&Alt&Read&_).
pose proof(Heap _ _ _ _ Alt);subst top.
exact(Read _ _(YGL _ _ _ _ _ _ _ _ _ _ Alt J)).
- intros item N R b len Seg p k I;destruct(Each p k I)as(top&a&b' &c&Alt&_&Idx&_).
pose proof(Heap _ _ _ _ Alt);subst top;exact(Idx item N R b len Seg).
- intros ad Need kind.
pose proof(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad(Need _ _ _ Cat)kind)as Res.
destruct Res as(l&d&n&c&A&W&B&C&D&E&G&H&_&_).
assert(Data:forall p k,Q p k ->YiJ p k l 24/\YiJ p k d(c*Yw0 kind)).
{ intros p k I;destruct(Each p k I)as(top&a&b' &c0&Alt&_&_&Lists).
pose proof(Heap _ _ _ _ Alt);subst top.
destruct(Lists ad(Need _ _ _ Alt)kind)as(l' &d' &n' &c' &A' &W' &_&_&_&_&_&H' &L' &R').
rewrite A in A';injection A' as<-.
destruct W as(V0&_&V16);destruct W' as(V0' &_&V16').
rewrite V0 in V0';injection V0' as<-;rewrite V16 in V16';injection V16' as Ec.
assert(Cs:c<dimword 64/\c'<dimword 64)by(pose proof(w2n_lt Yz);nia).
rewrite !N.mod_small in Ec by lia;subst c'.
exact(conj(YixG _ _ _ _ L')(YixG _ _ _ _ R')). }
exists l,d,n,c;do 8(split;[assumption|]);split.
+exists l,24;split;[intros p k I;exact(proj1(Data p k I))|lia].
+exists d,(c*Yw0 kind);split;[intros p k I;exact(proj2(Data p k I))|lia].
Qed.

Lemma YixH(parts:word 64->N->Prop)p k c l:
YwH parts p k ->(forall b n,parts b n ->YU b n c l) ->YU c l p k.
Proof. intros(b&n&I&Lo&Hi)A;specialize(A b n I);unfold YU in*;lia. Qed.

 
Theorem YixI {F}(b0 s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k:
Ykq b0 s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->
YdQ s dir(YiJ p k).
Proof.
intros((_&hp&parts&records&zones&old&fresh&ix&H&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (Cover&Rec&Zone)) &_) &_&_&Kai).
exists hp,parts,records,zones;split;[exact Cat|split;[|split]].
- intros b len[J|[(R& ->)|(ad&kind&R&Slot& ->)]].
+destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(YixH parts p k b len Cover _).
intros q m I;destruct(Sep q m I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
+exact(Rec b R).
+destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad R kind)
as(l&d&m&c&A&_&_&_&_&_&_&_& (q&sz&I&Lo&Hi) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind q sz R I);unfold YiJ,YU in*;lia.
- intros item N R b len Seg.
pose proof(Kai hp item H R N p k b len(or_introl(conj eq_refl eq_refl))Seg)as G;unfold YiJ,YU in*;tauto.
- intros ad R kind.
refine(YDM s _ _ _ _ _ _(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad R kind)).
intros b len I;pose proof(Zone ad kind b len R I);exact H0.
Qed.

 
Theorem YixJ {F}(s:state 64 F)bs tx msg fence first(owns Q:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->
(forall p k,Q p k ->Y7 s bs tx msg fence first(fun c l=>owns c l \/(c=p/\l=k))) ->
Y7 s bs tx msg fence first(fun c l=>owns c l \/Q c l).
Proof.
intros R Each;apply(Yf2g s bs tx msg fence first owns Q R).
- intros hp old fresh warm H Bl Tr Wa G r I p k c l J Seg.
destruct(Each p k J)as(top&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&Bl' &Tr' &Wa' &G' &_).
assert(Ro:forall r0,List.In r0((old++fresh)++warm) ->Ybe s hp r0)by(intros r0 K;exact(proj1(proj1 G r0 K))).
assert(Rn:forall r0,List.In r0((os++fs)++ws) ->Ybe s top r0)by(intros r0 K;exact(proj1(proj1 G' r0 K))).
assert(E1:old=os)by(refine(Yvr s hp top bs _ old os Bl Bl' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E2:fresh=fs)by(refine(Yvr s hp top tx _ fresh fs Tr Tr' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E3:warm=ws)by(refine(Yvr s hp top msg _ warm ws Wa Wa' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
subst os fs ws;exact(proj2(proj1 G' r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros p k J;destruct(Each p k J)as(top&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds p k(or_intror(conj eq_refl eq_refl)))as(A&B&C);split;[exact A|split;[exact B|]].
intros hp H;unfold Yo in H,Pt;rewrite Pt in H;injection H as<-;exact C.
Qed.
End QUB.

Module QZf.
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
Import Qkp QOn QVK QWZ Qd7 Qty QeH QcL QaR.





Import QEv QbA Qb9 Qoi Qdf Qe9 Qhv QkI Qem QwD QmQ Qrx QFY QOP Qsl Qkj QAJ QDJ Qdr QBg QDA.

Import QY QZ QaA Qpf QbV QeG Qar QA0 QhV QT QU QbG QsF Qan QI1 Qg6 QfH QxP Qy4 Qd5 Qa8 QmF QcB Qai Qcd Qq8 Qfy QQU QQR QuM QAB QBE QHo QN QG Qaz QvW QxF QfP QsX Qco QbO Qd0 QYS QfT QPE Qaq Qpv Qvo Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee QYH QYI Qy6 QzK Qa5 QEJ QtW Qcj QMj QlG QMF QUB QS3 Qfn QVM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaA Qar QbG QAJ QaR QfT QH7 QWT QmQ QXK QWe.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 



 
End QZf.

Module QYv.
Import Qcaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz QiD Qn6 Qbj Qaq Qas Qkj Qaxk Qad Qcj Qcb7.
Open Scope N_scope.
Import alignment.

Import QboQ Qc95 QGO Qcb4.

 
Definition YixK {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:=
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YPU cut st item extra) /\
Yav extra st/\Yav extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))).

Lemma YixL {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YPU cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(YhdT s dir X Y) /\
YDR s h buf X/\Yav X item/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\
Yjr s bs tx msg owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b n,YZ ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H(Res&St&Cache&Band).
destruct(YihH cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y
(fun _ _ J=>or_introl J)L PL B O A K F0 H Res)
as(X& (Rt&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Read&Shield) &Last) & (r&Named&Size&Live&Gap) &Away&Bounds&Cover&Ic).
destruct Res as(Nst&_&Sready&_).
assert(r=st).
{ refine(Ya7 s h h r st(YaQ _ _ _ Live)
(YaQ _ _ _(Sready h H))_);rewrite Nst in Named;now injection Named. }
subst r.
exists(fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l[[J|J]|J]S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l[J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+intros p k[J|J];[exact(Bounds p k J)|].
destruct Rt as(top&_&_&_&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(top=h)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k(or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+split.
*intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p&k&J&C).
exists p,k;exact(conj(or_introl J)C).
*intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End QYv.

Module QYw.
Import Qcb7 Qcaz Qcb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad Qcb8 QYv.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qc88 QOv Qfn QM9 QtW Qboy QIP QAJ.

Import Qc93 Qc94 Qb6U QdV QboQ Qkj QGO Qae QQ Qb4O Qa5 Qcj Qb9.
Import list.

Import Qc95 Qc96 Qb4N Qxb Qab QU Qaa Qes QG QJ Qah Qb6A Q95 QcL.
Import SourceSemantics.
Open Scope N_scope.

Theorem YixM {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhF true)s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
YbU s h ws item ->
evaluate(YhF true,s)=(Some(panSem.Return ret),t) ->
exists next,YixK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra/\Yb8 extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YixL cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(X&Adds&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as((Nst&Size&Live&Loc&Apart&Order&_) &St&CacheGap&Band).
assert(ix=st)by(apply(Ya7 s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:Yeth st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(Yetj initial(YhF true)s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&NextGap&Addr&Orig) &Kept).
assert(Origin:forall p k,YZ next p k ->YZ st p k \/
(88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yezv s t h top(YZ st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a(Adds p k J)C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l(or_introl(Adds p k J))S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(Yetl s h item Rd q l S)Fresh).
+split.
*intros p k[[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold YU;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YhdU s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(YPU cut st item extra)(YPU cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6A.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QYw.

Module QWK.
Import Qcb7 Qcaz Qcb4.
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
Import QaA QboU QbR Qxb Qar Qcv QT Qah Qau QbG Qan Qaj QfQ QQ QcB Qab Qai Q2b Qao QJ Qac Qcq Qaa Qaq Qas QG Qaqe Qb9B Qarp Qad Qae Qcb9 QYv QYw.
Open Scope N_scope.

Import QbNN Qcd Qaxi QbnQ Qpf Qw7 QbSv Q95 Qa5 QbNV QcL.

Import Qc96 Qc95 QboQ Qboe Qbq8 QboV Qkj.

Theorem YixN(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Ya9 start ws ->YbU s hp ws item ->
Yg3 s ws bs pl cut X item ->
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YixK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra/\
YbU t top ws next/\Yg3 t ws bs pl cut(YgN s t X)next/\Yb8 extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(YixL cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(Y&Adds&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as((Named&Size&Live&Loc&Gap&Order&_) &St&CacheGap&Band).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Ywx s ws bs pl cut X(YdG cut item)item Data(fun p l J _=>J))as Exact.
destruct(Yh5e input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)
Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
assert(Keep:Yb8 Y s t).
{ pose proof(YFR input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a(Adds p len J)C)]].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Ywx t ws bs pl cut _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_&_&From&_)].
- exact(CacheGap p len c l J(proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_&_&End&_);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_introl(or_intror Old))).
*pose proof(From hp H);unfold YU;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YhdU s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(YPU cut st item extra)(YPU cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
*intros key In;pose proof ProofBatch0104.QboV.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*intros p l[[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QWK.

Module QYX.
Import Qcb8 Qcb9 Qcb7 Qkj Qcb3 Qcb1 Qcaz Qcay Qw7.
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
Import Qpf Qboe Qbq6 Qbq7 Qbq8 QboQ QboT QboR QeG QT Qah Q95 QU Qau Qan Qaj Qbnl QlK QQ Qab Qai Q2b QJ QaV Qcd Qac Qaa QN Qaq Qas QG Qm1 Qaxr Qaxk Qad Qd0 QcL QcbA QYv QYw QWK.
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
Import Qc85 Qc92 Qc97 Qc98.
Theorem YixO {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
mapped s ->
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
YixK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R&Other)A B G D E Keep.
split;[|exact Other].
exact(Yih8 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YPU cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.

Theorem YixP(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
aligned 3 buf ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
Ya en(strlit "addr")addr ->Yni en tx addr ->
YixK cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
Yg3 en ws bs pl cut X item ->Yo en hp ->YbU en hp ws item ->
w2n ws+40<=w2n bs ->Ya9 start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next st',Yg3 t ws bs pl cut(YgN en t X)next/\
YixK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra/\Yb8 extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx(R&Static)Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yae _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Clear:forall p l,YdG cut item p l ->YU buf 64 p l).
{ destruct R as(_&_&_&_&_&Order&_).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(YhdQ en addr buf Me ltac:(pose proof(w2n_lt tx);lia)t rv Key KB Run)
as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(Yih3 en t ws bs pl cut X item buf L ltac:(lia)Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(Ywx t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom&Byte&Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold YB in C;lia. }
exact(YixO cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
Me(conj R Static)ltac:(lia)K Gl Dom Byte Keep).
- pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs cut item ->
Yg3 z ws bs pl cut X item/\YbU z h ws item).
{ intros p z h Site H Words.
refine(Yh5d en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(YihD cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(YPU cut st item extra)(fun _ _ J=>or_introl J)Me Key KB ltac:(lia)K ArgIx R Hit)
as[(R1&Words&K1)|(before&mid&val&Seen& (R1&Words&K1) &Mark&Exit)];
pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);
assert(Floor:forall b len,YZ st b len ->w2n bs<=w2n b/\YU buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yih2 start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)ltac:(lia)Clear
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
destruct(YixM cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' &New&K2).
exists item,st';split.
{ refine(YOL last t ws bs pl cut _ item L E _).
exact(Ywx last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(YixO cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra
(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YixN cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))
as(top&next&P&Al' &Grow&Rmid&WC&DM&Km).
assert(ClearNext:forall p l,YdG cut next p l ->YU buf 64 p l).
{ destruct(proj1 Rmid)as(_&_&_&_&_&OrderM&_).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(YixO cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra
(YQ _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K
(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yih2 start u last top buf rv bs cut st ws pl(YgN before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext
Align LocalK(YOL mid u ws bs pl cut _ next L Exit DM)(YwB mid u top ws next Exit WC)
Name' Size(Qaxk.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
destruct(YixM cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(YwB mid u top ws next Exit WC)Ev)as(st' &New&K2).
exists next,st';split.
{ refine(YOL last t ws bs pl cut _ next L E _).
refine(Ywx last ws bs pl cut _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite<-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
change(memory(Yl u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite(Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(YixO cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra
(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QYX.

Module QXt.
Import Qcaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz QiD Qn6 Qbj Qaq Qas Qkj Qaxk Qad Qcj QS3 QYv QYw QWK QYX.
Open Scope N_scope.
Import alignment.

Import QboQ Qc95 QGO Qcb4.

Import QcbB Qcb7 Qfn Q1X QaR.

Definition YixQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)item(extra:word 64->N->Prop) :=
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra
(fun _ ps rs zs=>forall p l,extra p l ->Ycw ps rs zs p l) /\
(forall flag h r,Yo s h ->FLOOKUP(globals s)(Yag flag)=Some(ValWord(Yx r)) ->
YaB s h r ->Yav extra r) /\
Yav extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))).

Lemma YixR {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
w2n arr+128<=w2n buf ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YixQ s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low(Name&Size&Live&Loc&Gap&Order&Reg) (Watch&Index&Cache&Band).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Y76 cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun _ ps rs zs=>forall p l,Y p l ->Ycw ps rs zs p l)).
{ destruct Reg as(T&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&TF&FM&_).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k[J|J];[exact(Order p k J)|specialize(Band p k J);unfold YU;lia].
- split.
+refine(Yej s bs tx msg fence first _ _(Yqu s bs tx msg fence first both extra(proj1 Reg)(proj1 Watch))_).
intros p k[J|[J|J]];[left;now left|left;now right|now right].
+destruct(YihQ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)
as(_&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_&h0&_&_&_&_&_&_&H0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&Apart) &_).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l[S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QXt.

Module QZI.
Import Qcaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz QiD Qn6 Qbj Qaq Qas Qkj Qaxk Qad Qcj QcbC QYv QYw QWK QYX QXt.
Open Scope N_scope.
Import alignment.

Import QboQ Qc95 QGO Qcb4.

Import QcbB Qcb7 Qfn Q1X QaR.

Import QS3.

Lemma YixS {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
YixK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\
YixQ s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros((Name&Size&Live&Loc&Gap&Order&Rt&hp&parts&records&zones&old&fresh&ix&
H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX) &St&Cache&Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj(fun p k S=>Order p k(or_introl S))_)))))).
split.
+refine(Yej s bs tx msg fence first _ _ Rt _).
intros p k[S|S];[now left|right;now left].
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
*intros p k A;exact(Protect p k(or_introl A)).
*intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+exact(Yej s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
*assert(r=st).
{ apply(Ya7 s hp hp r st(YaQ s hp r Ready)
(YaQ s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
*intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QZI.

Module QXN.
Import Qcaz Qcak QcbA QS3 QcbC Qkj Qcb0 QHo Qcaj Qad QaR.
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
Import QaA Qpf Qbq9 QboH Q8n QHB QboZ Qboa QeG Qar QA0 QT Q95 QU QbG Qan Qbo9 Qy4 Qbnl Qa8 Qai QJ Qb9 QN QG Qvo Qy6 QtW Qcj Qd0 QcL QTg QYv QYw QWK QYX QXt QZI.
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
Import Qc99 Qc9A QbqA QboQ QOv Qw7 Qboe QNV.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Definition YixT {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra:=
88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl cut X item/\
((forall p k,YdG cut item p k ->YLN buf tx packet p k) /\
YigV mid ws bs pl cut tx item) /\
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
YixQ s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.

Theorem YixU(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
Ydm en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Yni en tx addr) ->
Yj8 en bs tx buf arr ->YlL en bs bo buf(YdB sources) ->
YkA en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yms en msg ->Yg3 en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,YdG cut item p len ->YLN buf tx packet p len) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
Y3V cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
YkA t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)
(YgN en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
YigV mid ws bs pl cut tx item ->
YixQ en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
Yb8 extra en t/\
YixT cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(YgN en t X)sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YUE en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))
as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh2x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(Yih6 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Ywx en ws bs pl cut X(YdG cut item)item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbU en hp ws item).
{ refine(YWE en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YixR cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(YixP cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(YdG cut item)ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next&st' &Result&Returned&Keep).
split;[exact Keep|].
destruct(YixS cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New&PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(Ywx t ws bs pl cut _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(YigT en t ws bs pl cut item next hp buf tx packet
H(proj2 Bounds)K(proj1 Bounds)Band Result)as(_&_&_&_&_&_&_&NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_&_&_&_&_&_&_&Origin).
destruct(Origin p width0 High)as[J|(_&_&Fresh&_)].
+exact(FromMid original Seed p width0 J Early).
+pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(Yih7 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QXN.

Module QZ2.
Import Qc88 QTg QS3 QHo Qcaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad QcbD QYv QYw QWK QYX QXt QZI QXN.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QNV Qfn QRc QV4 Qcj Qvo Qkj QCn QaI QtW.




 
Import Qc8i Qcak Qboe Qb9.
Lemma YixV {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
YixT cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->Yb8 X s t ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s(fun h a b c=>Ylu X s dir packet h a b c/\
forall p k,extra p k ->Ycw a b c p k) ->
Reg t(fun h a b c=>Ylu X t dir packet h a b c/\
forall p k,extra p k ->Ycw a b c p k)) ->
YixT cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L&w&item&W&Data&Clear& (Peer&Rt&C) & (Watch&IndexGap&Cache&Band)) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,YdG cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:YixQ t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s(fun _ a b c=>forall p l,watched p l ->Ycw a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,Yo s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(Yhan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))
as(_&hp&parts&records&zones&old&fresh&ix&H&B0&C0&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_&Protect) &IX).
split;[exact(Yhci s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)(proj1 Watch)Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YFJ s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YFJ s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(Yh3B s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_&_&Prefix&_).
intros a A E;apply(Keep _ _ a Prefix);unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(Yhci s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YFJ s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YFJ s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End QZ2.

Module QZ7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QaA Qtc QbR QY QU Qac Qab QZ QQ QG Qaf QJ QcbE QYv QYw QWK QYX QXt QZI QXN QZ2.
Open Scope N_scope.


Import Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QYf Qjz Qem.

 


Import QcbD QTg QS3.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qpf Qw7 QOv QNV Qc8i QbR Qes Qar Qkp Qem QmQ Qhv Qty QY QU QrJ QbG QZ QiC QboB Qy4 QaY QQ Qi1 Qfk QaL Qbv Qab Qpv Qaf QJ Qac QiI Q77 QBh QeH Qjz QBf QcW Qb30 Qbj QaI QaR Qyk Qas QG Qvo Qkj QKw Qad Qbp QFm Qtc Qb31 Qauq QHo Qc8g.
Open Scope N_scope.

Lemma YixW {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
Yl t=Yl s ->
YixT cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YixT cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E(L&w&item&W&Data&Band& (Peer&Rt&Reg) &Watch&Index&Cache&Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(YOL s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(YihX s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yag flag)=Some(ValWord(Yx ix)))in Name.
change(YaB(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(Yvi(Yl t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ix)))in Name.
change(YaB(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(YuN s t bs tx msg fence first _ E Rt)|].
exact(Yhcf s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X
(YdG cut item)E Reg).
Qed.

Definition YixX {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources watched,
YixT cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YixT cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.

Lemma YixY {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(extra:word 64->N->Prop)=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h a b c=>Ylu X u dir packet h a b c/\
forall p k,extra p k ->Ycw a b c p k)in
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
memaddrs t=memaddrs s ->be t=be s ->Yb8 X s t ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s extra ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
Reg t extra) ->
YixX cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_&ws&item&_&_&_& (_&Rt&C) &_).
assert(Bounds:forall h,Yo s h ->forall p l,YdG cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(YixV cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QZ7.

Module QXO.
Import QcbE QTg QBg.
 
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

Import QaA QT4 QHB Qc8h Qbd QbR QeG Qc3r Qar Qjw Qaxe QA0 QhV QY QT Qah Q95 QU Qau QbG Qan QZ QI1 Qaj Qg6 QfH QxP Qb66 QCS Qc42 Qc3s Qc43 Qbo9 QboB Qc44 Qy4 Qbnl QQ QmF Qbb Qc4O Qai QdA Qbs Qaf QJ QaV Qac Qb9 QcbE QHo QgE Qjz Qn6 Qara Qeu Qay0 Qaa QaI QN Qaq Qas QG QAB Qaz Qvo Qc4A Qaxf Qaxt Qkj Qy6 QboA Qaxk Qc45 QbpE Qc47 QvW QtW Qc46 QxF Qc48 Qc8n QnM Qc8l Qc4R QrN QsX Qad Qcj QUn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7.
Open Scope N_scope.


Definition YPV {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=
YixT cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\
(forall p k,watched p k ->X p k) /\Yb8 watched scan u.

Theorem YixZ {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Carry X u) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb8 X u v ->Tables X u ->Tables X v ->Ydm u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YixX cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yb3 scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->YfM owns lo bs arr buf a) ->
(forall inner x s X key slot,reached Yb3 scan YgL inner ->Inv inner ->
reached YgL inner Yi5 x ->Inv x ->reached Yi5 x(Yh guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->Ydm s bs tx buf arr msg owns X ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
Yb5 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached Yb3 scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Yni s tx a) ->Inv t) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yzm u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnK u v msg E Sep).
- exact(conj(Yvj baseline u v tx wanted Obs(YGS u v tx wanted E))(YDj scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached Yb3 scan YgL inner ->Inv(Yl inner) ->
YFp YgL inner Inv YgL).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh4O initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhUl inner Inv(YP _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Yv7,YeNt in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh4N scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaxt.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhUi initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaxf.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeP7 initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhUj initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhUg s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\YhY s outer key)by(exists outer;auto).
destruct(YhUe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc42.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YixX cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YixY cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcg initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvj baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YH6 scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhUf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc43.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YixX cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YixY cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhch initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvj baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YH6 scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YhUh initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.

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

Theorem Yixa(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>Yic u hp sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YPV cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Carry X u) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yb3 scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached Yb3 scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Yni s tx a) ->Inv t) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YixZ cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YSt u v hp sources X E R)|split;[exact(YVE u v bs bo buf _ E P)|split;[exact(conj(Yhd0 scan u v bs tx sources E St)(YEP scan u v bs tx Mark(YLB u v bs tx E)))|]]].
split;[intro Seed;exact(Yh5h u v msg E(Hdr Seed))|split;[exact(conj(YixW cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Ynh u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YLP u v bs tx buf arr E Q)|split;[exact(YpE u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgJC u v hp sources X R D B W)|split].
+refine(YhUU u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YEP scan u v bs tx Mark _).
exact(YiP4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhcz scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh5k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhcn u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhV6 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf1e u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhV5 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YB in G.
rewrite(W _ _ y Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhUp initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.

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

Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

 

 
Theorem Yixb(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YPV cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached Yb3 scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydm s bs tx buf arr msg owns X ->YPV cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Yni s tx addr) ->
YVd start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvi s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(YgN s t X)t ->Ydm t bs tx buf arr msg owns(YgN s t X) ->
Yic t hp0 sources(YgN s t X) ->
YPV cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgN s t X)sources watched) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(Yixa cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)YbA=Some(ValWord buf))by(rewrite(YVn sys s _(YP _ _(proj1 M)_ _ Sys)(Yn _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh27 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yc6(YE bs)arr).
set(extra:=fun b len=>(YdB sources b len \/YPO bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybe s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yhp s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->Yoj s hp bo bo bs r ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya7 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yx r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc6;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc6;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YQV s hu ix Ready c w Sg)as Up;left;unfold Yc6;lia. }
destruct(Yh29 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgJD s t hp0 sources X(YgN s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh1y t bs bo buf extra(YdB sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh25 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YB,Yc6;lia. }
assert(WyT:forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YB in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YB tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Yb8(YPO bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YUE t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgN s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaR t bs)block_rows os0).
{ apply(Y3H s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh23);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybe t hpt r).
{ intros r I;apply(Yh24 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye0 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ysz t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya7 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yx r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEP scan s t bs tx Mark _).
exact(YiP3 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X
(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqQ scan t bs tx sources).
{ refine(Yhcy scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Ybz scan msg ->Yms t msg).
{ intro Seed.
refine(Yh31 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh5j s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcG bentry bs ->YcG t bs).
{ intro InitialIndex.
pose proof(Yhcp input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(YgN s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvj baseline s t tx wanted Obs Observed)(YH6 scan s t _ _ tx Snap E Outer))).
Qed.
End QXO.

Module Qcmt.
 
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
Import Qdf QaA QboU QboV Qpf QboD Qw7 QboG Qboe Qc92 QboE Qbq6 Qbq7 Qbq9 QbqA QOv QboH QboX QboF Qbq8 Q8n QHB QNV QboW QboQ Qc9A QboZ Qc98 Qc97 QboT Qc99 QboR Qc85 Qboa Qbd QbR Qxb Qes QeG Qar QA0 QhV QY QT Qah Q95 QU Qbnr QdV Qau QbG Qan Qaj Qbo9 QboB Qy4 Qbnl Qa9 QlK QQ Qaro Qa8 QcB Qab Qai Qvp Q2b QJ QaV Qcd Qac Qb9 Qcay Qcaj Qcb0 Qcb3 Qcaz Qcb1 QHo Qcak QLv QeH Qjz Qara Qaa QGO QRc Qbj QaI QaxV QaR QN Qaq Qas QG Qm1 Qaz Qvo QbNN Qaxr Qaxt Qkj Qy6 Qaxk QtW Qarp QfP Qad Qa5 Qcp Qcj Qd0 Qae QcL Qcb5 Qcb2 Qcb4 Qboc.
Open Scope N_scope.
Import alignment.
Import panLang.
Import Qbod Qcb6 Q8n.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Lemma scan_region_weaken {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(P Q:(word 64->N->Prop)->Prop):
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->(forall Y,P Y ->Q Y) ->
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Q.
Proof.
intros(Runtime&top&ps&rs&zs&os&fs&ix&P0&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last)Sub.
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[exact(conj Heat(fun q N0 R0=>Sub _(Protect q N0 R0)))|exact Last].
Qed.
Lemma Yixc {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:
w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->w2n bs<=w2n cut ->Yo s h ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs<=w2n h/\
(forall Y,YDR s h buf Y/\Yav Y item/\Yav(YZ st)item ->
YDR s h buf(fun p k=>Y p k \/Yazd pl lo p k) /\
Yav(fun p k=>Y p k \/Yazd pl lo p k)item/\Yav(YZ st)item).
Proof.
intros PL BA BC H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yo in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Ya7 s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Yazd in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Yh34 pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem Yixd(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
Ydm en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Yni en tx addr) ->
Yj8 en bs tx buf arr ->YlL en bs bo buf(YdB sources) ->
YkA en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yms en msg ->Yg3 en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,YdG cut item p len ->YLN buf tx packet p len) ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Y3V cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Yh32 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh2x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(Yih6 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Ywx en ws bs pl cut X(YdG cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbU en hp ws item).
{ refine(YWE en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YihI cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st
Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&Nx&_).
pose proof(Nib nib Nx)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->YgS pl bo a \/Yazd pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yazd,low;specialize(Lo nib Nx);lia]. }
assert(LocAll:forall p k,YZ item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Marked:forall u,reached index_body en Yco u ->
exists h,Yo u h/\YbU u h ws item/\
Yh2H u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yav Y item)).
{ intros u Hit.
destruct(YihC cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh5d en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)index_body en Yco u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(YihG cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)
as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q Nq Q;exact(proj1(proj2(proj2(Protect q Nq Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yo in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh34 pl low item Y LocAll))
as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(Ykc input ctxt s0 k sys Yco u D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YFR input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(YihE cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)
as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yixc cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu
(scan_region_weaken u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>YDR u h buf Y/\Yav Y item/\Yav(YZ st)item)
(YihG cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)
as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Yixc cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh36 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr
(scan_region_weaken before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>YDR before top buf Y/\Yav Y item/\Yav(YZ st)item)
(YihG cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)
as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh2p before top Y b len ->Y b len \/YZ st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya7 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yh2q input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yha before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YFR input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
refine(YFR input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh37 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qcmt.

Module Q08.
Import QS3 Qfn Qkj Qas QBg.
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

Import QaA QHB Qboc QeG Qar QA0 QhV QT Qah QbG Qan QI1 Qaj Qg6 QfH QxP Qy4 QQ Qa8 QmF Qai Qaf QJ Qcb6 QTg QUn QHo Qaa QN Qaq QG QAB Qm1 Qaz Qvo Qaxt QvW QtW QxF QfP Qd0 QVU QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q8n Qcmt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yixe(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YPV cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ybz scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(Yixb cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YeOi start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)Yb3 scan _ _
(YP _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh33 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources
(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yixd cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YixU cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End Q08.

Module QZO.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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

Import QQU QQR QYS QPE.





Import QYH QYI QzK Qa5 QEJ QMj QVV QXX Qsl Qkj Qdr QBg QDA.

Import QY QZ.

Import Qir Qpf QbV QeG QhV QT Qah QU QsF Qan QI1 Qg6 QfH QxP Qd5 Qa8 QmF QcB Qai Qaf Qcd Qq8 Qfy QDJ QuM QAB QWy QBE Qaa QG Qaz Qy6 QvW QtW QfP QsX Qco QbO Qd0 QIP QBU Qy4 QA0 QxF QHo Qkp QN QOn QVK QWZ Qd7 Qty QeH QcL.

Import Qaq Qpv Qvo Qxs QM3 QnJ QzO QcM QpL Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 QCn Qbz QSA QMg QGv Qw7 QWq Qee QEv QbA Qww Qb9 Qoi Qdf Qe9 Qhv QkI Qem QlG QwD Qrx Qcj QFY QaA Qar QbG QAJ QaR QfT QH7 QWT QmQ QXK QWe QMF QWA QUB QZf QVM.
Open Scope N_scope.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yixf(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
(forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx) ->
YdQ b dir(Yqk Q) ->
Yxj b dir buf tx Q ->
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
Ymi t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ym8 bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YJT en dir ->Yps en dir tx ->
Yxj b dir buf tx(YdG(Ydz arr)item) ->Ysh b bs ->
YbY b tx ->named_storage_index_covered b X ->
Ydm b bs tx buf arr msg owns X ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet/\Yjg b hp dir registry regions X/\
YkY registry regions records zones/\
forall p len,retained p len ->
(forall c k,regions c k ->YU p len c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YU p len c k) /\YU p len ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
YsF(fun p k=>YdG(Ydz arr)item p k \/Q p k)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros retained Span0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q9&
(Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhWu b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/retained p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(Yihp b bs tx buf arr msg owns X retained Work))).
refine(conj _(conj _(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R c l Seg.
destruct(Span h r H0 Key R c l Seg)as(U&V0&G0&Gap).
refine(conj U(conj V0(conj G0 _))).
intros p k[Y|Y];[exact(Gap p k Y)|exact(proj2(proj2(proj2(Extra h r H0 Key R c l Seg)))p k Y)]. }
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(Yiho b origin hp registry regions packet X retained Group _) (conj _ Private)).
- intros p len Part.
pose proof(Away p len Part)as Clear.
destruct Part as[Part|Part].
2:{ destruct Runtime as(h&_&_&_&Pt&_&_&_&Tf&Fm&Mf&Fh&_).
assert(h=hp)by(unfold Yo in A,Pt;rewrite A in Pt;now injection Pt);subst h.
destruct(Span0 p len Part)as(Low0&Width0&Bound0);refine(conj Low0(conj Width0(conj _ Clear)));lia. }
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)Clear))).
- refine(Yihn b hp dir registry regions X retained Accounts _).
intros parts0 c k Piece p len[Part|Part].
+exact(Yihm t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp parts0 c k Piece p len Part).
+destruct Limit0 as(top&ps&rs&zs&Catalog&Limit&_).
refine((fun J=>Limit c k J p len Part)_).
refine(Ywn b b top hp dir ps parts0 rs zs Catalog _ c k(or_introl Piece)).
intros;reflexivity.
Qed.

Theorem Yixg(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
(forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx) ->
YdQ b dir(Yqk Q) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) ->
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
Ymi t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ym8 bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YJT en dir ->Yps en dir tx ->
YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpA tx i q) ->
Yj8 b bs tx buf arr ->YBc b ->
Yro sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev) ->
YbY b tx ->named_storage_index_covered b X ->
Ydm b bs tx buf arr msg owns X ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd X origin b hp registry regions packet/\Yjg b hp dir registry regions X/\
YkY registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymw tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
YsF(fun p k=>YdG(Ydz arr)item p k \/Q p k)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros retained Span0 Limit0 End0 Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(Yihs sys b bs tx msg fence first owns buf arr dir
(YdG(Ydz arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(Yha _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
assert(Extra:Yxj b dir buf tx Q).
{ refine(proj1(Yihs sys b bs tx msg fence first owns buf arr dir
Q(proj1 Input)Prot Pair Origin Limit _)).
intros h ix H N R;split;[exact(proj1(Old h ix H N R))|].
intros p k c len(Jq&_)Part;pose proof(End0 h ix H N R c len Part p k Jq)as G;unfold YU in*;tauto. }
refine(Yixf t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws Q Span0 Limit0 Extra
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q9&
(Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
assert(Clear:forall c k,Ymw tx prev c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k) ->YU p len c k).
{ intros c k Er Gap;destruct Part as[Part|Part];[|exact(Gap p len Part)].
exact(Yiht t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part c k Er). }
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|(Pre&Gap)];[|exact(Clear c k Pre Gap)].
destruct Part as[Part|Part];[|destruct(Span0 p len Part);left;lia].
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange&RecordGap).
split;[intros c k Z;exact(Clear c k(proj1(Segs c k Z))(proj2(Segs c k Z)))|exact(Clear ad 24 RecordRange RecordGap)].
Qed.
End QZO.

Module Q13.
Import QS3 QTg QWy QUn QVU Qkj QBg.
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

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad QVV QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q8n.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yixh input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let cut:=Ydz arr in
let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YPV cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK scan u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
forall reserve X,
YsF reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm scan bs tx buf arr msg owns X ->
Yic scan hp0 sources X ->
Y7 scan bs tx msg fence first(fun b n=>owns b n \/YdB sources b n) ->
(forall p k,YdB sources p k ->w2n fence<=w2n p) ->
Y3W cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcG bentry bs ->YcG scan bs) ->
Yod bentry bs bo arr tx buf wlo scan ->
(forall a,YB tx 72 a ->memory scan a=memory bentry a) ->
Yby scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybz scan msg ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->
(forall p k,watched p k ->X p k) ->
(forall item,Yg3 scan ws bs pl cut X item ->
YixQ scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->
Inv last.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit Inc Context.
pose proof(YiPE scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4b scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihi scan bs tx msg fence first bo buf dir owns(YdB sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhd1 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybz scan msg ->Yms scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5i scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YPV cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLB scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YGS scan scan tx wanted eq_refl)(YTT scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply YiPv;lia).
pose proof(Yixe cut input ctxt s0 k sys scan last scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Time Run Cut)as Done.
exact Done.
Qed.
End Q13.

Module QYJ.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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










Import QXX.






Import Qir Qah Qaf Qaa QIP QBU.











Import QWA QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL.






Import QEv QbA Qoi Qdf Qe9 Qhv QkI Qem QwD Qrx QFY QOP Qsl QDJ Qdr.

Import QDA.

Import QZ QbV QsF Qd5 QcB Qcd Qq8 Qfy QQU QQR QuM QBE QsX Qco QbO QYS QPE Qpv Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 Qbz Qw7 QWq Qee QYH QYI Qy6 QzK Qa5 QEJ Qcj QMj QlG QMF QUB QVM QAJ QfT QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU Qkj QBg QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QTt QdE.
Open Scope N_scope.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma apart_inside(q:word 64)n b len p k:
YU b len q n ->w2n q<=w2n p ->w2n p+k<=w2n q+n ->YU b len p k.
Proof. unfold YU;lia. Qed.

 
Theorem Yixi {F}(b0 s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first q m(R:word 64->N->Prop)p k:
Ykq b0 s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first q m R ->
R p k ->w2n q<=w2n p ->w2n p+k<=w2n q+m ->
YdQ s dir(YiJ p k).
Proof.
intros((_&hp&parts&records&zones&old&fresh&ix&H&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (Cover&Rec&Zone)) &_) &_&_&Kai)In Lo Hi.
exists hp,parts,records,zones;split;[exact Cat|split;[|split]].
- intros b len J;apply(apart_inside q m b len p k);[|exact Lo|exact Hi].
destruct J as[J|[(Rr& ->)|(ad&kind&Rr&Slot& ->)]].
+destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(YixH parts q m b len Cover _).
intros c l I;destruct(Sep c l I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
+exact(Rec b Rr).
+destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)
as(l&d&j&c&A&_&_&_&_&_&_&_& (u&sz&I&Lu&Hu) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind u sz Rr I);unfold YU in*;lia.
- intros item N Rr b len Seg.
pose proof(Kai hp item H Rr N p k b len(or_introl In)Seg)as G;unfold YiJ,YU in*;tauto.
- intros ad Rr kind.
refine(YDM s _ _ _ _ _ _(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)).
intros b len I;exact(apart_inside q m b len p k(Zone ad kind b len Rr I)Lo Hi).
Qed.

Theorem Yixj(b:S)bs pl rows n bo arr tx log buf cell dir floor
packet stop msg fence first item(Q:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Y7 b bs tx msg fence first(fun c l=>owns c l \/Q c l) ->
YdQ b dir(Yqk Q) ->
(forall h r,Yo b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx r)) ->YaB b h r ->Yav Q r) ->
Yav Q item ->
(forall p k,Q p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))) ->
YixQ b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item Q.
Proof.
intros owns(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)
RT(top&ps&rs&zs&Alt&Read&Idx&Lists)Window Item Range.
assert(top=hp)by(pose proof(proj1 Alt)as P;unfold Yo in H,P;rewrite H in P;now injection P).
subst top.
pose proof RT as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h.
split.
2:{ split;[|exact(conj Item Range)].
intros flag h r P N R p k c l J Seg;destruct flag.
- exact(Window h r P N R p k c l J Seg).
- assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
pose proof(Idx r N R c l Seg p k J)as Gap;unfold YiJ,YU in*;tauto. }
pose proof(YKM _ _ _ _ _ _ D)as Mini.
set(X:=Q);set(area:=Yqk Q);set(need:=Ys1 b hp dir).
assert(Pieces:forall c l,Yeo b hp dir parts need zones c l ->forall p k,Q p k ->YU p k c l).
{ intros c l J p k I;pose proof(Read c l(YGL _ _ _ _ _ _ _ _ _ _ Alt J)p k I)as Gap;unfold YiJ,YU in*;tauto. }
assert(Lim:Yhaq b need area)by(intros ad R;exact(Lists ad(R _ _ _ Alt))).
assert(New:YcM b hp dir(YPq parts X)need(YGu zones(fun _ _=>area))).
{ apply Yiwf;[exact(YhdC b hp dir parts need zones area Mini Lim)| |].
- intros c l J;exact(Fits c l(or_intror J)).
- intros c l Piece d j J;exact(Pieces c l(or_introl Piece)d j J). }
assert(Ret:forall c l,Ycw parts records zones c l ->
Ycw(YPq parts X)need(YGu zones(fun _ _=>area))c l).
{ intros c l(C&A&Z);apply Yiwi;split;[exact C|split];intros ad;[intros R;apply A|intros j u v R;apply Z];exact(R _ _ _ D). }
assert(Protected:forall p k,Q p k ->Ycw(YPq parts X)need(YGu zones(fun _ _=>area))p k).
{ intros p k J;pose proof(Fits p k(or_intror J))as Fit;split;[exists p,k;split;[right;exact J|split;lia]|split].
- intros ad R;pose proof(Pieces ad 40(or_intror(or_introl(conj R eq_refl)))p k J);unfold YU in*;lia.
- intros ad j q len R(_& (u&w&Ar&Lu&Hu));specialize(Ar p k J);unfold area,YiJ,YU in*;lia. }
split;[exact(Yej b bs tx msg fence first _ _ RT(fun _ _ A=>or_intror A))|exists hp,(YPq parts X),need,(YGu zones(fun _ _=>area)),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l Pq;exact(Ret c l(Sep r I c l Pq)).
- intros c l Pq;exact(Ret c l(Safe c l Pq)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Pq&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Pq)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Rgap);split;[exact Rd|].
intros c l Pq;exact(Ret c l(Rgap c l Pq)).
Qed.

 
Definition YFn(pl bo:word 64)(lo:N)(a:word 64):=
YgS pl bo a \/ (w2n a+24<=w2n pl+64/\lo<=w2n a).

Lemma Yixk bs pl rows n bo arr tx log buf fence first packet(stop:word 64)lo:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n buf ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
forall a,YFn pl bo lo a ->YfM owns lo bs arr buf a.
Proof.
intros owns Lo PL Buf Early a[E|(Top&Low)];[exact(Early a E)|].
split;[exact Low|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split;[left;left;left;do 5 right;split;reflexivity|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

 
Definition Yixl(bentry scan u:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources(wlo:N)(watched:word 64->N->Prop):=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
((exists X,YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
Ydm u bs tx buf arr msg owns X/\
Yic u hp0 sources X/\
YlL u bs bo buf(YdB sources) /\
(YqQ scan u bs tx sources/\
mark_step scan u bs tx) /\
(Ybz scan msg ->Yms u msg) /\
YPV(Ydz arr)scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\
(YcG bentry bs ->YcG u bs) /\
(Yod bentry bs bo arr tx buf wlo u/\
(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\
Yby u msg) /\
YmK scan u tx(YFn pl bo wlo) /\
YkE scan u tx.

 
Definition Yixm(b final:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Q:word 64->N->Prop):=
exists mid last rv hp0 outer sources,
reached YbN b Yb3 mid/\
FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yix mid tx hp0 outer sources/\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) /\
evaluate(Yb3,mid)=(Some(panSem.Return rv),last) /\Yl final=Yl last/\clock final=clock last/\
Yb8 Q b mid/\account_snapshot b mid bs tx/\Ybz mid msg/\
Yixl b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo
(fun p k=>Q p k \/YdB sources p k).

Theorem Yixn input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>YdG(Ydz arr)item p k \/Q p k in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YF2 item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
let High:=YdG(Ydz arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo en ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
(forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YZ q c len) ->
(forall w prev,YaC sys w prev ->YpA tx prev item) ->
(forall c len,Q c len ->Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->
Yixm b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words Each Move Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeCd b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
destruct(history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&
X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,YdB sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Yre tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yei mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(proj1(Each c len J)) (Seed c len J)). }
set(Src:=YdB sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Yre tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcA tailfin h0(Yx r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YPH mid bs tx msg fence first owns Q Src _ _).
- exact(YixJ mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yej mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdQ mid dir(Yqk Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YEk mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixI b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixi b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists mid,last,rv,h0,outer,sources.
refine(conj Site(conj Name(conj Directory(conj Floor(conj Pair(conj Above(conj Eval(conj Exit(conj Clock(conj _(conj StableB(conj WarmMid _)))))))))))).
{ intros p k a J Cell;exact(proj1(proj2(proj2(CarryQ p k J)))p k a(conj eq_refl eq_refl)Cell). }
assert(NibOrigin:FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Ylf input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YFn pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YFn pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->YfM owns lo bs arr buf a).
{ intros a J;refine(Yixk bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
unshelve epose proof(Yixh input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo Both
D RootSys(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Site))U P Key reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia)Name Exit _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya7 mid top' top actual item(YaQ mid top' actual Rd')
(YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yixj mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
destruct(Each p k J)as(Low1&q& (Span&_& (w&prev&Live&Gap) &_) &Seg).
destruct(Span p k Seg)as(Base1&Width1&End1).
refine(Move w prev Live p k ltac:(lia)ltac:(lia)End1 _ z l Z).
intros x m X0;destruct(Gap x m p k X0 Seg);[now right|now left].
- intros p k[J|J].
+destruct(Each p k J)as(Low1&q& (Span&_) &Seg);destruct(Span p k Seg)as(_&_&End1);auto.
+pose proof(proj1(SrcSpan p k J));split;[lia|right;split;lia]. }
destruct Loop as(Scan& (Desc&Kept) &Snap).
exact(conj Scan(conj(conj Desc(fun a J=>Kept a(Up a J)))Snap)).
Qed.

Theorem Yixo input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YsX(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpA tx i q) ->
YBc b ->
Yro sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev) ->
YbY b tx ->named_storage_index_covered b initialX ->
Ydm b bs tx buf arr msg owns initialX ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet/\Yjg b hp dir registry regions initialX/\
YkY registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymw tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
let High:=YdG(Ydz arr)item in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo en ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
(forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YZ q c len) ->
YdQ b dir(Yqk Q) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) ->
(forall c len,Q c len ->Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->
Yixm b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words Each Limit0 End0 Carry.
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx).
{ intros p k J;destruct(Each p k J)as(_&q& (Span&_) &Seg);destruct(Span p k Seg)as(A&B&C);split;[lia|auto]. }
refine(Yixn input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words Each(fun w r R0=>Move w r ws item R0 LiveEntry)Carry).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(Yixg sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input).
Qed.
End QYJ.

Module Qcmu.
Import QbV Quw QTt Qb9B Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarh Qarg Qarl Q2b Qarm Qaqe Qarn Qaro QaeI Qeu QdT Qih QQ Qoh Qeq QcY Qdx QcU Qg1 QG Qac QbD QaO QlC QfW QbI Qva.
Local Abbreviation body:=Yco.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qarp Qjb Qh8.
Local Example suffix_keeps_nibble:keeps_key YaH YsP body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yixp input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n YG<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n/\YB b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->
YEr s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdKS body s(YiB a(memory s a))Ye79 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(Ywc _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye79 in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye78 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yo9 YbjI body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ykj en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(Yfg _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye6r start s en z cap a lower val M Base Root U P(YZg _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye6q en z nib a val(YP _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye70 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye6o start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye6p start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qcmu.

Module Qcmv.
Import Qcmu QbV Quw QTt QboV.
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
Local Abbreviation YgP:=(YhF true).
Import panLang.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ye1X.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yco)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yixq input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->
Yh2n s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall b n,Yh2p s hp X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->
YEr s(Yh2p s hp X) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall y top,Yl y=Yl t ->Yo y top ->
Yh2n y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,Yh2p s hp X b n ->YB b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yixp input ctxt s0 k sys s t ret nib hp a lower(Yh2p s hp X)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(Yo(Yl y)endp)in Heap;rewrite Exit in Heap;change(Yo t endp)in Heap.
unfold Yo in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(Yh2o s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal(@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal(@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End Qcmv.

Module Qcmw.
Import QbV Quw QTt Qb3M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO QCL Qcw QcU Qzo QcY Qdx Qeq.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau.

Import QiY QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw Qql Qu9 QgN Qzs Q3F QyZ Qex QfE QaO Qa1 Qkw QqE Qwe QaU.
Import list.
Import extra.
Import QaEu QCL Qam QY QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB QG Qaa QQ QdN Qbv QU Qbc QaO QgV Qae QC3 QbI QxK Qai QbH Qyp Qva QfW Qu9 QiW QC8 QQj Qbw QQv Qi1 QaL Qaj QaYS Qf8 Qav QZ Qad Qau.
Import SourceSemantics.
Import Qy9 Qb7 Qav QaU Qaa Qrq QaEx Qkw.

Import QcU Qeq Qcz QfW QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq QZ Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qve Qfk QaY QiB QaW QgI QcD Qbg QQv QbX QdP Qbw Qao Qaf Qag Qbu QjD Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai Qcw QeK QzI Qah.
Import Base.
Import QlK QNQ Qcd QcL Qm1 QcB Qcw Qcq QaM Qai QaS Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qan QdE QaWu QCr Qzs.
Import panLang.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")Ynj root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yixr input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys root_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
Yo en base ->w2n hp<=w2n base<=w2n Yz ->
Ya9 start ws ->YbU en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,Yo last stop/\ w2n base<=w2n stop<=w2n Yz/\ YbU last stop ws item/\
(forall lo hi,YFv en ws hp lo hi ->YFv last ws hp lo hi) /\
YVu start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k sys en root_read D Sys Visit);exact Startup. }
destruct(Yho root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (root_read,en)Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YVu start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YDq en last addr ret Ce);[|exact Run].
exact(YDG input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YBS en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycpc en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qcmw.

Module Qcmx.
Import Qcmw QbV Quw QTt QbMO.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO QCL Qcw QcU Qzo QcY Qdx Qeq QeS QnF QaZ Qim QbJ Qdo QbK Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 QdY QcX Qn3 Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qoj QpY QpX.
Import QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM QbX Qbu Qah Qqh Qor QqD QvE QMm QiO Qft QyH QqZ Qql QuX Qf8 Qwz Qu9 QgN Q3F QyZ Qex QfE QaO Qkw QqE Qwe QaU QaEu Qi1 Qam QY QQv Qbw Qa9 QrV Qt1 Qvn Qh8 QcB QdN QgV QC3 QbI QC8 Qai Qyp Qva QfW QiW QQj QaL QaYS Qy9 Qb7 Qrq QaEx Qab Qcz Qeb QbQ QaQ QcC QeT Qac QaH Qaq Qfj Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz QdM QcN Qgj Qc6 Qqr QpF Qlt QfB Qbo QaB Qfl QvH Qno Qb2 Qve Qfk QaY QiB QzI Qdn QaW QgI QcD Qbg QeK QdP QjD Qjp QaCw QrR Qbd QbD QaEp QaEt QAN Qby QaYP QT1 QeL QwF QlK QNQ Qcd QcL Qm1 Qcq QaS Qfz QdE QaWu QCr Qb3M Qbs Qaan QaA QaV Qgo QfD Qg5 QgX Qe0 Qfh Qdu Qco Qf2 QfC QbC Qdb Qfs Qf1 Qdi QeB Qbx Qa7 Qey Qd2 QdS Qek Qdm Qc8 QcE Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA Qdc Qa5 QfL QhZ Qcl QfZ Qbt Qb1 Qgm QcF QiM Qkc Qdy Qf7 Qgg Qj0 QgK QcW Qbj QaI Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI Qeu QdT Qih Qoh Qg1 QlC QgT Qdd Qbf Qbi Qlf QgS Qml Qmm QlE Qjn QhN Qmj Qib QlV Qms Qku QlO Qmu Qmv Ql0 QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p Qlb QaY0 QkH QlA Qhq QaY1 QaY2 QfV QaCE QarS QMJ Qyw QbR QkX Qfi QlS Qatp Qau8 Qc5 Qgv QqY Q6F QcK QfU Q5d Qoe QsC Qaqg Qll Qsx Qf0 Q4i Qfd Q65 Qdt Qacn Qaqi QNZ Qaqj QeG Q57 Qars Qxb Qasq QzS Qau6 QFJ Qau7 Qasr Qarv QLb Quz QKg Qarw QaYG QpK QZe Ql3 Qq2 QzJ QDm QEd QDC QmA Qhm QTv Qit QaE QjK QLF Qo0 QPL QUK QU1 QyP QSQ Qtv QFT QvF QRL QUq QT2 QR6 QVq Qsk QU5 Qiw QKJ Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk QfF QaE1 QOI Qvy QaE2 Q3f QaE3 QWv QaER QgM QF2 Qqu Q8z QaES Qn8 QaCL QXl QaET Q7D Q8B QHj Q73 QkZ Q4K Q8C QaNj Qb9 Qcj Qkj QwI Qnv QeX QbS Qmk QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 QoT QyD QO0 QKT Quy QR4 QRt QSd QSe Qys QLq Qsp QPj QRX QxG QSI QsT QSf QTf QlP QJn QTb QgD QQc QIX QKe QTq QTi QTc QSV QyE QB7 Qkk QHQ QVG QVH QCJ QTE QV2 QWm QWb QoX QDq QW9 QV3 QW0 QabT QRZ QXI Q3h QUT QabZ Qabd Qaba QoK Qn4 Qeg QPF Qt6 QP3 QRI QHD Qa4 QsB QQB QaAr QaAz QaJS QaJb QMS QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QX4 QaJm QaJp QaZT QaZS QaZU QaBs Q5C Qaar Qaat Qaau QWa QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 Qgx Qky QjW QaXF Qiq QSL QmY QDh QIU QaXx Qah4 QqU Qaxi Qaxk Qaxm Qaxo Qaxl Qaxp QaNI QAK Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QLN Q8x Qcx Qann QaXV Qbh Q7I QaWv QuS Qaxr QbHX QaWt QaVG Qaxn QRY Qaum QQ7 QatS QVJ QVQ QVX QW2 Qawc Qmn Qte Q6G QIw QZD Qnq Qawa QatN Qasz QpT QBa Qawb QarI Q0Y QiH Qhw Q0I Qawf QPP Q7Q QNA Q9E QaB8 Q23 QaBC Q4J Q2O QaB7 Qy7 Qc9 QaCb Q0E Q2V Q2F Q3Z Q3P Q5A Q5B Q6N QLe Q1F QZc QY7 QaCM QaC6 QaCQ Q5N QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QabF QaCc QabG Q7O Q9N QabE QabH Qab2 Qab3 QabA QabB QabI QaCd QaCh QaZz QabJ QabK QaBo Qwd QA6 QN0 QYL Q4g QabL Qawg QawZ QaC8 QaCF QIH QLY QaCK QQM QaCf QawY QabM QawV Q86 QawU Qaxa Qn9 Qv6 QrM Qaxb Qpv Q7C QaEd QaE5 QBv QarJ QXo QaDh QQk QOF Qnu Qaxc Qaxd Q1d QAy QcI Qa2b QrJ QsP QmW QZy QZK Qe6 Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw QhV Qaxf QdL Qaxg Qaxh Qaxj Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QnM Qaxz Qay0 Qay1 Qay2 Qay3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
Local Lemma storage_get_binding:Yco=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
Theorem Yixs input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yco before ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->
Yo before h ->w2n h<=w2n Yz ->YbU before h ws item ->
lower<=clock(snd(evaluate(Yco,before))) ->
reached Yco before YvM cache ->
exists h',Yo cache h' /\YbU cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YxR in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T1);
first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with
|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*
end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(Yixr input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(YwB before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YQ _ _ _ _ RootRun Me0)).
 
destruct(Ya2 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with
|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*
end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(Y0J e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yl u2)=Yi);change(code(Yl z2)=Yi);rewrite EqFr;exact Cu1. }
 
destruct(Ya2 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Yfwa _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya2 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya2 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yo ?c _/\_=>
assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);
exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(YwB z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YvM in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfwZ _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
End Qcmx.

Module Qcmy.
Import Qcmx QbV Quw QTt QbNN.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.
Open Scope N_scope.
Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QbMO Qaxq Qcd Qaqe Qaxm QcL.
Theorem Yixt input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->w2n hp<=w2n Yz ->Ya9 start ws ->
YbU s hp ws item ->Yav X item ->
lower<=clock(snd(evaluate(Yco,s))) ->YEr s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YeOT start s X lower M(Yae _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yixs input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yx item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End Qcmy.

Module Qcmz.
Import Qcmv Qcmy Qcd QY Qpf QbV Quw QTt Qcmt.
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
Import Qdf QaA QboU QboV Qpf QboD Qw7 QboG Qboe Qc92 QboE Qbq6 Qbq7 Qbq9 QbqA QOv QboH QboX QboF Qbq8 Q8n QHB QNV QboW QboQ Qc9A QboZ Qc98 Qc97 QboT Qc99 QboR Qc85 Qboa Qbd QbR Qxb Qes QeG Qar QA0 QhV QY QT Qah Q95 QU Qbnr QdV Qau QbG Qan Qaj Qbo9 QboB Qy4 Qbnl Qa9 QlK QQ Qaro Qa8 QcB Qab Qai Qvp Q2b QJ QaV Qcd Qac Qb9 Qcay Qcaj Qcb0 Qcb3 Qcaz Qcb1 QHo Qcak QLv QeH Qjz Qara Qaa QGO QRc Qbj QaI QaxV QaR QN Qaq Qas QG Qm1 Qaz Qvo QbNN Qaxr Qaxt Qkj Qy6 Qaxk QtW Qarp QfP Qad Qa5 Qcp Qcj Qd0 Qae QcL Qcb5 Qcb2 Qcb4 Qboc.
Open Scope N_scope.
Import alignment.
Import panLang.
Import Qbod Qcb6 Q8n.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yixu(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yas in
reached QG.entry_call start root sys ->reached root sys index_body en ->
Ya9 start ws ->
lower<=clock(snd(evaluate(index_body,en))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
Ydm en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Yni en tx addr) ->
Yj8 en bs tx buf arr ->YlL en bs bo buf(YdB sources) ->
YkA en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yms en msg ->Yg3 en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,YdG cut item p len ->YLN buf tx packet p len) ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Y3V cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Yh32 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Work Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(End:w2n ws+40<=w2n bs).
{ pose proof Data as(_& (l0&h0&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yj in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->;lia. }
destruct(Yih6 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Ywx en ws bs pl cut X(YdG cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbU en hp ws item).
{ refine(YWE en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YihI cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st
Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&Nx&_).
pose proof(Nib nib Nx)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->YgS pl bo a \/Yazd pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yazd,low;specialize(Lo nib Nx);lia]. }
assert(LocAll:forall p k,YZ item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Marked:forall u,reached index_body en Yco u ->
exists h,Yo u h/\YbU u h ws item/\
Yh2H u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yav Y item)).
{ intros u Hit.
destruct(YihC cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh5d en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)index_body en Yco u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(YihG cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)
as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q Nq Q;exact(proj1(proj2(proj2(Protect q Nq Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yo in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh34 pl low item Y LocAll))
as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(Ylf input ctxt s0 k sys u Yco D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(Yixt input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))).
- intros u h Hit Tables Hu.
destruct(YihE cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)
as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yixc cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu
(scan_region_weaken u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>YDR u h buf Y/\Yav Y item/\Yav(YZ st)item)
(YihG cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)
as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Yixc cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh36 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr
(scan_region_weaken before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>YDR before top buf Y/\Yav Y item/\Yav(YZ st)item)
(YihG cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)
as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh2p before top Y b len ->Y b len \/YZ st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya7 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ylf input ctxt s0 k sys before Yco D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Seen))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yixq input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yha before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(Yixt input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
refine(Yixt input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh37 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qcmz.

Module Qcn0.
Import QbV Quw QTt Qarp Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarh Qarg Qarl Q2b Qarm Qaqe Qarn Qaro QaeI Qeu QdT Qih QQ Qoh Qeq QcY Qdx QcU Qg1 QG Qac QbD QaO QlC QfW QbI Qva.
Local Abbreviation body:=Yco.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem Yixv input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yz ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n YG<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n/\YB b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->
YEr s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdKS body s(YiB a(memory s a))Ye79 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(Ywc _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye79 in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye78 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yo9 YbjI body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ykj en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(Yfg _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye6r start s en z cap a lower val M Base Root U P(YZg _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
destruct(YEf input ctxt s0 k sys _ en D Sys(Yn _ _ _ _ _ _ At Here))as(owner&nib&B&N&Order).
rewrite(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init)body s _ en C eq_refl Here)),Bs in B;injection B as<-.
exact(Ye6q en z nib a val(YP _ _ C _ _ Here)N ltac:(lia)Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye70 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye6o start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye6p start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qcn0.

Module Qcn1.
Import Qcn0 QbV Quw QTt Qbnz.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QbR Qes Qcv QT Qah QU Qaxq Qno Qau Qan Qaj Qdy QfQ QQ Qab Qai Qc8 Q2b QfW Qao QJ Qac Qara Qarr Qcq QlS Qoh Qaa QaI QN Qaq Qas QG Qaqe Qaxr Qkj Qaxi Qarp Qad Qa5 Qaxp Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
Theorem Yixw input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys get_body u ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj u hp bo out bs r ->
Yo u hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
(forall b n,P b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yav P r ->
sourceBase<=w2n ws ->YbU u hp ws item ->Yav P item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall before cache h,reached get_body u Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
Ya u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
(exists stop,Yo v stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz) /\
forall b n a,P b n ->YB b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(Yho get_body u v(w2n hp)rv(proj1 Mu)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Span).
pose proof(Qau.Yae _ _ _ D)as Base.
assert(Range:Ygd u).
{ exists hp;split;[exact H|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(get_body,u)(Yn _ _ _ _ _ _ Sys At)eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Pt&_&_&Align).
unfold Yo in Ptr;rewrite Ptr in Pt;injection Pt as<-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(Ye1W get_body u u v key rv(reached_root _ _)(proj1 Mu)A Run)
as[Frame|(en&fin&before&last&rv' &Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(Y50 u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs&Slot&_&_&_&Ready&_).
destruct(YoQ en fin bs(Yx r)rv'(proj1 Men)Bs Slot Mark)as(en2&fin2&val&k2&E2&X2&_&T&K&V&SetRun).
assert(Ready2:Ybe en2 hp r).
{ destruct Ready as(L&W&Wd&C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(Yly en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yl en2)=memaddrs(Yl en));rewrite E2;reflexivity.
- change(be(Yl en2)=be(Yl en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(Yl en2)c0=memory(Yl en)c0);rewrite E2;reflexivity. }
assert(H2:Yo en2 hp)by(change(Yo(Yl en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav Q r ->
forall b n a,Q b n ->YB b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1&Q2&Q3).
change(memory(Yl fin)a0=memory(Yl en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(Ykj en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3
(proj1(Yfg Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1&Q2&Q3&_);lia. }
destruct(Yho(Yh guestFn_record_pre_state_read)en fin(w2n hp)rv' (proj1 Men)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid&Ptr&Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 Qc8.block_pointer_after_init)(Yh guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(Yo(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(Yl fin))(strlit "ws")=FLOOKUP(globals(Yl en))(strlit "ws"));rewrite X2,<-E2.
exact(Yap _ _(proj1 cache_setter_retains_ws)(Yh guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(WB:YbU before mid ws item).
{ apply(YwB fin before mid ws item Back).
apply(YeOU en fin hp mid ws item(YwB u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(get_body,u)))<=clock(snd(evaluate(Yco,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(Yco,before))))by(rewrite Read;exact End).
assert(Sites:YEr before P).
{ apply(YeOT start before P lower M(Qau.Yae _ _ _ D)U Pr(Yn _ _ _ _ _ _ Sys Site)EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' &Hc&Wc).
exists ws,(Yx item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88&B24&Bhp&Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(Yixv input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold YB in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End Qcn1.

Module Qcn2.
Import Qcn1 QbV Quw QTt Qbo0 QdT.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qbnz QbR Q65 Qes Qarw QeG QY QT Qah QU Qau Qan QZ Qaj Quz QaN QQ QLb Qaro Qab Qai ProtectedGlobal Q2b QJ Qac Qara Qarr Qfd QlS Qaa QaI QN QaZ Qaq Qas QG Qaqe Qb4N Qaxr Qkj Qaxi Qaxk Qad Qa5 QcK Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Yixx input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys get_body u ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj u hp bo out bs r ->
Yo u hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->

w2n h0<=w2n hp ->FLOOKUP(globals u)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->
YaB u hp ix ->Yav(Yum owns buf)ix ->
(forall b n,YeO9 owns buf ix b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->
Yav(YeO9 owns buf ix)r ->
sourceBase<=w2n ws ->YbU u hp ws item ->Yav(YeO9 owns buf ix)item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall before cache h,reached get_body u Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
Ya u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
Yeth ix h0 buf owns v/\Yb8 owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(Yixw input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor
Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)
as((stop&Ptr&Ast&Span) &Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(Yap _ _(proj1 storage_index_global_closed)(get_body,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.
Theorem Yixy input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj en hp bo out bs r ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->

Ya en(strlit "addr")addr ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(forall b n,YET bs r b n ->YU b n buf 64) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0/\w2n bs<=w2n b) ->(forall b len,owns b len ->YU b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->
YaB en hp ix ->Yav(Yum owns buf)ix ->w2n bs<=w2n(Yx ix) ->
Yav owns r ->Yav(YZ ix)r ->
sourceBase<=w2n ws ->YbU en hp ws item ->Yav(YeO9 owns buf ix)item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall b n,YW4 ws item b n ->YU b n buf 64) ->
(forall before cache h,reached index_body en Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yeth ix h0 buf owns t/\Yb8 owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0
Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n Yz)by lia.
eapply(Yh1l start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption;
[|split;[exact(Yh1c hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg&Rg)Arg NameG ReadyG WG Get Lower.
apply(Yixx input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(Yn _ _ _ _ _ _ At GetAt)
U Pr Rg Hg Al Hi Floor);
[exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |
exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|
intros before cache h Seen;exact(Entries before cache h(Yn _ _ _ _ _ _ GetAt Seen))|
exact Arg|exact Get|exact Lower].
+intros b n[[O|(-> & ->)]|Seg].
*specialize(Owned b n O);lia.
*lia.
*pose proof ReadyG as(L&_&Wide&C).
destruct(Yha getter hp _ _ _ _ C L Wide b n Seg)as(B1&B2&B3).
pose proof(YQV getter hp ix ReadyG b n Seg);lia.
+intros b n c len[[O|(-> & ->)]|Seg]SegR.
*exact(ApOwns b n c len O SegR).
*pose proof(Apart c len(or_intror SegR))as Ap2;unfold YU in*;lia.
*exact(ApIx b n c len Seg SegR).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(YwB en _ hp ws item eq_refl WC).
Qed.
End Qcn2.
