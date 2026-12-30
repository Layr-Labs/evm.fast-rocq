From Candidate Require Import ProofBatch0043 ProofBatch0009 ProofBatch0000 ProofBatch0018 ProofBatch0037 ProofBatch0056 ProofBatch0042 ProofBatch0054 ProofBatch0064 ProofBatch0028 ProofBatch0004 ProofBatch0055 ProofBatch0074 ProofBatch0076 ProofBatch0036 ProofBatch0022 ProofBatch0030 ProofBatch0047 ProofBatch0087 ProofBatch0023 ProofBatch0027 ProofBatch0024 ProofBatch0014 ProofBatch0005 ProofBatch0026 ProofBatch0015 ProofBatch0057 ProofBatch0013 ProofBatch0016 ProofBatch0116 ProofBatch0142 ProofBatch0134 ProofBatch0125 ProofBatch0086 ProofBatch0046 ProofBatch0075 ProofBatch0035 ProofBatch0135 ProofBatch0044 ProofBatch0077 ProofBatch0128 ProofBatch0067 ProofBatch0001 ProofBatch0070 ProofBatch0080 ProofBatch0020 ProofBatch0012 ProofBatch0088 ProofBatch0089 ProofBatch0104 ProofBatch0103 ProofBatch0078 ProofBatch0065 ProofBatch0069 ProofBatch0072 ProofBatch0051 ProofBatch0084 ProofBatch0093 ProofBatch0063 ProofBatch0118 ProofBatch0073 ProofBatch0045 ProofBatch0129 ProofBatch0034 ProofBatch0006 ProofBatch0094 ProofBatch0126 ProofBatch0132 ProofBatch0053 ProofBatch0059 ProofBatch0068 ProofBatch0052 ProofBatch0079 ProofBatch0082 ProofBatch0101 ProofBatch0117 ProofBatch0058 ProofBatch0066 ProofBatch0091 ProofBatch0007 ProofBatch0092 ProofBatch0090 ProofBatch0003 ProofBatch0120 ProofBatch0123 ProofBatch0133 ProofBatch0130 ProofBatch0122 ProofBatch0081 ProofBatch0127 ProofBatch0124 ProofBatch0114 ProofBatch0136 ProofBatch0102 ProofBatch0119 ProofBatch0060 ProofBatch0049 ProofBatch0096 ProofBatch0099 ProofBatch0121 ProofBatch0062 ProofBatch0083 ProofBatch0071 ProofBatch0041 ProofBatch0019 ProofBatch0061 ProofBatch0038 ProofBatch0105 ProofBatch0131 ProofBatch0039 ProofBatch0011 ProofBatch0095 ProofBatch0141 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0025 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0021 ProofBatch0100 ProofBatch0097 ProofBatch0106 ProofBatch0085 ProofBatch0098 ProofBatch0138 ProofBatch0111 ProofBatch0112 ProofBatch0137 ProofBatch0140.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QcN0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 Qbsv QadI QaPB Qno QY8 Qakp Qae.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaOj Q3u Q3N QLQ QrW Qmd Qax.
Local Example delegation_ws:keeps_key(strlit "ws")Ynx Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:
mapped call ->YG ev ->owns fence(w2n first-w2n fence) ->
reached Ycy call Ygk head ->
Yo call written ->YSS call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields)Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold Yo in H,P,Q;rewrite H in P;injection P as <-.
unfold Yo in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+ intros k[-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(YwK call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region
H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold Yj;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yq by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.

End ClearArea.
End QcN0.

Module QcxR.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh QaWp Qbg.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.
Import Qb5L QwC.
Import QbP9 QaA Qas Qaz.
Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->Data frame call ->
Data frame y /\forall w,Yj after frame 168=Word w ->YzE after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,Yit frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YG frame ->Yj after frame 112=Word msg ->
Yc8 after frame msg ->Ysb after msg bs ->
YOT after msg stop ->w2n stop<=scratchStart ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w & Ev & Slot & Handle)Recipient(w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YD depth frame)by(unfold YD;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:Ysb en msg bs /\Yj en frame 168=Word w /\YzE en msg w).
{ refine(Ydsy depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold Yj in *;rewrite Mem;auto.
- unfold YzE,Yj in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YaAE depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbQ YaX depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaN _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(YafO depth x frame msg te q(proj1 Md)Cur
(Yca depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:YD c frame)by(unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbN _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.

End ClearArea.
End QcxR.

Module Qc9I.
Import QbZx QSR QbEj Qc9H Qj8 QaD.
Import QcN0 QcxR QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh QaWp Qbg.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.
Import Qb5L QwC.
Import QbP9 QaA Qas Qaz.
Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YH<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(YbCs call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.

End ClearArea.
End Qc9I.

Module QbH0.
Import QbEj Qac.
Import lemmas.
Import QaOj QSR QIR QMY QrK Qj8 QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 Qbsv QadI QaPB Qno QY8 Qakp Qae.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YH<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal(s t:S):
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yep tx log s ->YoW s tx fence ->
Yep tx log t /\YoW t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay(after depth finish handler:S)v:
YZ after bs tx msg fence first owns ->
Yep tx log after ->YoW after tx fence ->
reached Yax after YaX depth ->
Yx depth=Yx after ->
mapped depth ->YD depth ev ->YG ev ->YdJ ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,depth)=(Ydq true v,finish) ->
lower<=clock finish ->Yl handler=Yl finish ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J call ->J y) ->

Yep tx log handler /\YoW handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbN _ _ _ _ Hit)
(Qbg.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yx Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.

End ClearArea.
End QbH0.

Module QdLr.
Import QgD QXp.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qh0 Qn8 Quz Qn7 QZ QtA Qcn Qac QbW QmF QN Qaq Qar Qi4 QqW Qad Qcb QcX.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcH QlV QjB QeW QaG QaR.

Import Qos Qah Qa2 QU Ql8 ProtectedGlobal QalP QQ QY QdL Qan.
Import pan_commonProps.


Import Qaf8 QEJ QatL.
Import list.


Import QaHc Qaua Qbf QJ Qac Qab.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaGv QaJH QaGt QaCC Qak6 QAE QdH QaE Qai Qap Qa2 ProtectedGlobal Qah Qfo QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QY8 QaMQ QaTT.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import QasL QalQ Qb9 Qaoq QaS Qpa QOx Qaf8.


Import QbUH Qav Qj8 QbLp QhJ Qabi.
Local Example restore_keeps_ev:
call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->YG child ->YD h child ->Ya h(strlit "msg")msg ->
Ya h(strlit "prep_reservoir")bank ->
Yau h ->YbH bs tx log bo arr floor ->
YjE h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior & Live & Floor)Clear Eval Init.
destruct(Yahu h t _ Eval)as(err & Err).
destruct(Yaea h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaB journal_call Yw7 h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(YP _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\YD u child /\locals u=locals h).
{ destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh(Yb8 h en eq_refl Links)Bounds(YHZ h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(Yqb en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late
count i hp r N Lt Slot H(YGK en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YD z child);unfold YD.
rewrite(YbD(strlit "ev")_(Ybw(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 4)Yw7(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YaAj u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yrp u t world bs lo hi(Yv item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yh4 u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Ykw u hp world item Low Ready b len Reg)as Fit.
unfold YA in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YS in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(Ybkp u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)
Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.

End ClearArea.
End QdLr.

Module QcN1.
Import Qf3.
Import QbM QdJ.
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
Import QbW QaO Qe0.

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno QY8 Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Definition cache_below(s:S)cut:=
forall world item,YaA s world item ->YbR s cut world item.

Lemma cache_below_seed(s:S)cut:Yo s cut ->cache_below s cut.
Proof.
intros H w i(h & Ptr & _ & _ & _ & Ready).
pose proof(Yc7 s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
Ya50 s t bs tx msg other ->cache_below s cut ->
YZ s bs tx msg fence first other ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(YDK s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:YaA t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(YDK s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Yb7 t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,YZ s bs tx msg fence first X ->
YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YhY s bs tx msg fence first other X More RT)as Both.
pose proof(Ycz8 s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yd4 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End QcN1.

Module Qbsw.
Import Qcb.
Import Qf3.
Import QbM QdJ.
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
Import QbW QaO Qe0.

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno QY8 Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.

Import QcN1 QadI.

Import Qc8y QWB QhK Qan Qih QdZ Qcn Q3u QLQ QrW Qmd Qax Qah QQ Qbv Qag Qbg.

Definition auth_band(start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n YF<=w2n a /\Yho start a /\Ya9 start a.

Lemma auth_band_cases(start:S)bs pl bo frame msg tab a:
(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a ->
(YiS pl bo a \/Yit frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")Ynx Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:
mapped call ->Yx call=Yx after ->
Yo call written ->YSS call head written ->w2n bs<=w2n written ->
reached Ycy call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_ & _ & _ & _ & Words)Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yo after written)by(unfold Yo in *;now rewrite <-G).
refine(Yfyz after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold Yo in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.

End ClearArea.
End Qbsw.

Module Qbmh.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QaOj QadI Qbsv Qap Qb1.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QME QDZ QaR QaG Qa9 QaA Qaq Qbf QaBa.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv(s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a.
 
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop(s:S)fresh:
reserved_loop_live s ->YZ s bs tx msg fence first fresh ->
(YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(YasP s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold Yo in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(YuV s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(Yvn s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros((L & Rest) & Dat);exact(conj(conj(Ydit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.

End ClearArea.
End Qbmh.

Module Qbn9.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QaOj QadI Qbsv Qap Qb1.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma loop_live_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qazq QbPn QXd QaU QEY.





End loop.

End ClearArea.
End Qbn9.

Module QcN2.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import Qc8z.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->
YZ s bs tx msg fence first Kx ->Yb5 20 Kx key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\Yc4 s tx ->live t /\Yc4 t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit & Cover)T K V Run(((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:Yj s msg 152=Word tab).
{ unfold Yj;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yj s tab 72=Word(n2w 0)).
{ unfold Yj;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,YZ s bs tx msg fence first R ->
Lay t /\Scan t owns /\YZ t bs tx msg fence first R /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\
Yj t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(YhY s bs tx msg fence first owns _(proj1 Sc)
(YhY s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Yct key 20 x ->exists b len,(Kx b len \/R b len) /\YA b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(Yf1W s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(YdFc s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Ydcn t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YA;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End QcN2.

Module Qc9J.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
List.In row(YBg(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
Yj s(YLr(Some block)bs tx msg)(record_offset row)=Word dst ->
YZ s bs tx msg fence first Kx ->Yb5(record_key_size row)Kx key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\Yc4 s tx ->live t /\Yc4 t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit & Cover)T K V Run(((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,YZ s bs tx msg fence first R ->
Lay t /\Scan t owns /\YZ t bs tx msg fence first R /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\
(forall h r,Yo s h ->Ybb s h r ->Yj s msg 152=Word(Yv r) ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(YhY s bs tx msg fence first owns _(proj1 Sc)
(YhY s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Yct key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YA b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(YfvA s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(YhkV s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(YdFc s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Ydcn t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YA;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(Yj s msg 152=Word(Yv r))in Sl.
assert(E:tab=Yv r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yv r)88)by(left;auto).
pose proof(YOw s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YA;rewrite Yq by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+ intros R _((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End Qc9J.

Module Qc9K.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import QcN2.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah Qc9J.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->live call /\Yc4 call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->live z /\Yc4 z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true YaC dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.

End ClearArea.
End Qc9K.

Module QdLs.
Import Qc9K QaSL QIR QMY Qb9 QbEj Qaz6.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import QcN2.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah Qc9J.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call /\Yc4 call tx) ->Yep tx log call ->YoW call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->(live z /\Yc4 z tx) /\Yep tx log z /\YoW z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YLr side bs tx msg)(record_offset row)=Word dst ->
YZ call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=YaC) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yep tx log z /\YoW z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(YhY call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some true)YaC Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End ClearArea.
End QdLs.

Module QbLq.
Import QIR QMY QSR QbH0 QaD Qj8 Qaz.
Import QavX QZB Qaiq Qair QaCO.
Import Qcr QV7 Qbv QhN Qcv.
Import Qbmh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QaOj Qavz QadI Qbsv QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbn9 Qzv Qagl Q3N QSP QKu.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya7N:forallb(phrase_tree_check YuB account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log /\w2n log+YH<=w2n tx /\
Yep tx log u /\YoW u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeM(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)b.
Lemma getter_plan: reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDq s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,YuB q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaU o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA t msg).
{ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-.
exact(YGS sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YUv input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdX body call Live body).
{ refine(YZN body call Live(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YaGc body call Live lower YuB account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End ClearArea.
End QbLq.

Module QcN3.
Import QbM.
Import Qbmh Qawt QZB Qair.
Import Qbsw QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Theorem reserved_sponge_frame(start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->Yo entry hp ->Yo t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n Yy<=w2n a ->memory t a=memory entry a) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry ->live t /\(Yc4 entry tx ->Yc4 t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(Yl8 entry hq hp Hq H)as ->.
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(YapE entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End QcN3.

Module Qc9L.
Import QbLq Q0t QSR QbdO Qaz Qf8 QbH0 Qj8 QaRn QaT.
Import QU.
Import QbM.
Import Qbmh Qawt QZB Qair.
Import Qbsw QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import QcN3 Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynx root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
live larger en /\Yb5 32 larger hp /\(Yc4 s tx ->Yc4 en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(Yl8 _ hq hp Hq H)as ->.
destruct(YbNm s t hp clen _ _ _ ret Ms H Cap Clen(Yabk start s M Base Root)Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymq hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YF)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:YZ en bs tx msg fence first larger).
{ refine(Ya83 s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold YA].
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End ClearArea.
End Qc9L.

Module QdLt.
Import QbLq Q0t QSR QbdO Qaz Qf8 QbH0 Qj8 QaRn QaT.
Import QU.
Import QbM.
Import Qbmh Qawt QZB Qair.
Import Qbsw QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import QcN3 Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qc9L QbuX Qh5 Qbo.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\Yc4 x tx in
(forall en x y v dst desc,reached root s YiA en ->reached YiA en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc4(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y(_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YbNk en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YP _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd4 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End ClearArea.
End QdLt.

Module QdLu.
Import QZB QaCO QabZ QaLy Q7X QamX.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QaOj QcNT QaPB Qes Qfn Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA u msg).


Theorem loop_journal_data(s t:S)hp top cnt:
mapped s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp top log ->
YG ev ->owns log YH ->YbH bs tx log bo arr floor ->
P s ->Scan t ->P t /\(Yc4 s tx ->Yc4 t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yo t top)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:YwP s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Ya03 s t bs tx msg fence first owns log YH hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(YdBY s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yaox t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yj;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yj t msg j=Yj s msg j).
{ intros j Hj;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Yma w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YhY s bs tx msg fence first owns _ Tables
(YhY s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\YA b len a /\
~(w2n log<=w2n a<w2n log+YH)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:YZ t bs tx msg fence first R).
{ refine(YU5 s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Yb7 t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t w bs lo hi(Yv item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:YaA t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yh4 s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(Ytb s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YA in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd4 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd4 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.

End ClearArea.
End QdLu.

Module QdLv.
Import QdLu QbLo QZB QcvT Qh5.
Import Qm9 Q3N.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QcvS QWm.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\Yc4 x tx).
Lemma code_48_set(s t:S)dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yb5 32 owns key ->Yj s tx 48=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(YfbP s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YeHv start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->YZ s bs tx msg fence first R ->
YZ t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(YhY s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Yb5 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yd3a s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_ & _ & New & _).
exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->
Ybt s log ->
Yb5 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
Yj s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J & Cap)Q Tab K0 Value Slot Run((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YCk root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yj en tx 48=Word dst).
{ unfold Yj;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yo s q ->w2n q<=w2n top /\w2n top<=w2n Yy /\YPn s en q top log).
{ intros q Hq;rewrite(Yuz _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YeHC start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Ykg)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(Yc4(Yl t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YP _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.

End ClearArea.
End QdLv.

Module QdLw.
Import QaO.
Import QbLq Q0t QSR QbdO Qaz Qf8 QbH0 Qj8 QaRn QaT.
Import Qagk Qa3 QaV QbC QfG.
Import QdLt QdLv QaGX QrW QaOI QaFH Qqw Qd7 QaW QdI QaA Qas Qh5 QJ.
Import QU.
Import QbM.
Import Qbmh Qawt QZB Qair.
Import Qbsw QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import QcN3 Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qc9L QbuX Qh5 Qbo.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy call ->
reached Ycy call YiC hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach YiC hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YG child ->(forall a len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbH bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycy call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->Yc4 x tx ->(live R y /\Yc4 y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YaNu call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(Yaig hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcG u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ykg)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiA en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X & RX)EvalX.
pose proof(YaN _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp /\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End ClearArea.
End QdLw.

Module QdLx.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QaOj QcNT QaPB Qes Qfn Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA u msg).

Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit s ->lower<=clock t ->
Ybt s log ->
mapped s ->Ya s(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst)End.
assert(Reg:Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\YA b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YA;destruct Cases as[->| ->];rewrite Yq by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yb8B s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yj;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yj;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.

End ClearArea.
End QdLx.

Module QdLy.
Import QbLq QaRn QbH0 QCT QDp QaT.
Import QZB.
Import QbZB QdLx QIr Q3N Qm9 QRV QW1 QAy QT9.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qbsw QpP.
Import Qbmh.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qbn9 Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QbLo QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(Yc4 en tx ->Yc4 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(Yc4 en tx ->Yc4 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Ybpp start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDb s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y1w en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YbJL start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG en u tx(proj1 Map)Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(Yx3 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvT dst key val value
Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YP _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.

End ClearArea.
End QdLy.

Module QdLz.
Import QbLq QSR QbH0 Qj8.
Import QavX QZB Qaiq QOx.
Import Qbo QbZD.
Import Qbmh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QaOj Qavz QadI Qbsv QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbn9 Qzv Qagl Q3N QSP QKu.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YG ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0 & Rows0);split;[|exact(YDq ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YbNo s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YP _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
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
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA y msg).
{ exact(YHT sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(Yl8 sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGS sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.

End ClearArea.
End QdLz.

Module QdLA.
Import Qbma QbLq Qa2 Qj8 QaD Qah.
Import QavX QZB Qaiq QOx.
Import QU.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QaOj QadI Qbsv Qap Qb1.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qbmh Qagk QaFH Qazq QXd QdP.

Import QcN1 Qa95 QbeT Ql2 Qtl Qah Qig Qcr QaR Qes Qa9 Qh5.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yy ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->
YG child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0 /\len=24)in
live entry /\Yc4 entry tx ->cache_below entry written ->
(live t /\Yc4 t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0)Below.
pose proof(YbnD head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Ybbz head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(Yayr _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Yoy _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(YvM entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YbRR entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End ClearArea.
End QdLA.

Module QcN4.
Import QavX QZB Qair.
Import Qbsw QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in
live entry /\Yc4 entry tx ->live t /\Yc4 t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZo o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfrY entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(Yl8 _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End QcN4.

Module QdLB.
Import QavX QZB Qair.
Import Qbmh Qawt.
Import Qbsw QpP.
Import QcN4 QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in
live entry /\Yc4 entry tx ->exists key,Yo entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\
Yc4 t tx /\YZ t bs tx msg fence first(Ykn owns key) /\
Yb5 20(Ykn owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(YZo(Some(panSem.Return rv))I))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(YbRc entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(Yl8 _ top(Yaa hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(Yd0z start entry t rv M(Yad _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:Yebt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(Yebq written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(Yl8 entry h hp Ph H)in Ready.
destruct(Yc1 entry hp row b0 len Ready Seg)as(_ & Le);unfold YS;right;exact Le. }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(Ye3Y entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.

End ClearArea.
End QdLB.

Module QdLC.
Import QbLq Qbsn QaSL QbH0 Qf8 Qaz QaT QaO.
Import QavX QZB Qair.
Import Qbsw QpP.
Import Qbmh Qh5.
Import QbC QU Qao.
Import QcN4 QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qbn9 QaOj QbxM QY8 QaPB Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import QXd QdLB QOr QakV QaB QEc QlG QcN2 QaA Qas QwC QcT QfT.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ymj x ->
QJ.entry_call x(strlit "recover_authority")[Ytu]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in

(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x /\Yc4 x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Ykn owns key)written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\Yc4 t tx /\Yb5 20(Ykn owns key)key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Ymj(strlit "recover_authority")[Ytu])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Ymj child[Ytu]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YP _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YP _ _ _ _ Run Mx).
destruct(Ydi u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(YbaP call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaB _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(YTh warm_addresses call mid None(proj1 Mc)SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(YA0 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:YZ sub bs tx msg fence first(Ykn owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(YyX z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Ykn owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final & RowsF).
pose proof(YP _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDq fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Ymj[Ytu]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.

End ClearArea.
End QdLC.

Module QdLD.
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import QavX QZB Qaiq Qair QaCO.
Import Qawt.
Import Qbsw QpP.
Import Qbmh.
Import QN6 QWB.
Import Qa2 Qau Qaj Q8g.
Import Qft Qag Qmc Qdd.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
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

Import Q8O QW1 Q83 QavA.

Import QaOj QaPB QbxM Qarb Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QdZ.
Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import Qbn9 QV8 QFo QLQ Qzv QKu QbLq.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaU r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry /\Yc4 entry tx ->(live t /\Yc4 t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log entry ->YoW entry tx fence ->
Yep tx log t /\YoW t tx fence).
Proof.
intros D start U Pa Origin Root(Fr & _ & rec0 & Cur & Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y4L entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:Ya9 start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y65 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(Yhk after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next & Hn & Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjH entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YFU _ depth(proj1 M)To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YadZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.

End ClearArea.
End QdLD.

Module QdLE.
Import QIR QMY QSR QbH0 QaD Qj8 Qaz.
Import Q0t.
Import QavX QZB Qaiq Qair QaCO.
Import QbPq.
Import Qbsw QpP.
Import Qbmh.
Import Qah.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig Qakp Qno QY8 Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QaOj QaPB QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QbgZ QQP QwC Qao Qbr Qcp Qafw.
Import QbP9 Qbn9 QbLq QaEh Qzv QKu QOx Qix QSP QWB Q3N QrW QN6.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex u /\Yc4 u tx).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Theorem authorization_key_write(s t:S):
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(YbCu s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>YbJD s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(Ya03 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvn s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(YvM s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower(origin:S)body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->
reached Ycy origin body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydm Ycy=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.

End ClearArea.
End QdLE.

Module QdLF.
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import QavX QZB Qaiq QOx.
Import QbZJ.
Import Qbsw QpP.
Import Qbmh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QQP QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qap QLQ QDi Q3u QSP QrW QbI Qiu Qjn Qbr QcZ.

Import QN6 Qagl Qzv Q5V.

Import QAV Qbw Qah.

Import Qbn9 QaOj Qbsv QadI Qan3 Qbe Qik.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a)frame addresses Ex in
mapped x ->YD x frame ->YG frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->Yps f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\Yc4 call tx ->(live t /\Yc4 t tx) /\
(w2n log+YH<=w2n tx ->Yep tx log call ->YoW call tx fence ->
Yep tx log t /\YoW t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,YiS pl bo a \/Yit frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YbCt x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(YaUW x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgH body call a(proj1 M)(YSz x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top
(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YGS call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(YwK call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(YZP frame Fr).
Qed.

End ClearArea.
End QdLF.

Module Qc9M.
Import QcN0 QcxR QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh QaWp Qbg.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.
Import Qb5L QwC.
Import QbP9 QaA Qas Qaz.
Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(Yebr call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)).
{ unfold Yj in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y4X frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.

End ClearArea.
End Qc9M.

Module QdLG.
Import QbLq QSR QbH0 Qj8.
Import QavX QZB Qaiq QOx.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QaOj QadI Qbsv Qap Qb1.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qbmh Qagk QaFH Qazq QXd QdP Qh5.
Local Example accepted_calls:
allcalls(strlit "recover_authority")YiC=[] /\
allcalls(strlit "validate_authorization_checks")YiC=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:
mapped start ->reached QG.entry_call start Ygk head ->
lreach Ygk head YiC m ->
evaluate(YiC,m)=(r,last) ->YaU r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YKo f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDq s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKo f=true ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yfo _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Yal1 q=true ->lreach YiC m q s ->evaluate(q,s)=(o,t) ->
YaU o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Ya7x start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Ybxn s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(YvM s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymq _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+ intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(Yvn s mid written second hp _ Pair H Top(Ymq _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))
D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0
(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(Yl8 s h0 hp H0 H)as Eq0;subst h0.
refine(YGS s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ymq _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+ intros k[->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(YwK s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold Yj;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(Yaa hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach YiC m YUZ mid)by(exact(Yqt _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEG YUZ mid Joint(fun _=>false)YbhS Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqt _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbQ _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaN _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(YbLr f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YP _ _ _ _ Pub Mm) (f_equal(@Yx _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Ybyl m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.

End ClearArea.
End QdLG.

Module QdLH.
Import QaD.
Import Qc9I Qbsn QbH0 QbEj.
Import Qf8.
Import QdLs Qaz6.
Import QaXg QavX QdLw QZB.
Import QdLy QdI.
Import Qd7.
Import QdLz QaOI QaDV.
Import Qbsw QpP.
Import QcN1 QdLA Qau.
Import QbUp Qa0f.
Import Qbmh QbK9 Qcr Qh5.
Import Qazq QXd QdLC.
Import Qc9K Qah Qba.
Import QdLD QwC.
Import QbLq QdLE Qby QCM QaA Qas.
Import Qih.
Import QcN4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN Q9P Qht Qcp QQP QaE Qawr Qast QFo Qy7 QHM QHN.
Import Qawc Qain QavR QavS QatY Qal7 QN5 Qan1 QarO Qars Qama QbC.
Import Qap.

Import Qagl Qzv Q5V.
Import QAV.
Import QakU Qajs Qagx Qar Qaq QYx Qaio Qa3 QKu Qalv QIq QDZ.
Import QdLF Qbn9 Qc9M.
Import QcN0 QcxR QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh QaWp Qbg.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.
Import Qb5L QwC.
Import QbP9 QaA Qas Qaz.
Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Import QbP1 QOr QadC Qdp QlG QbDF Qay6 Qes.
Import QbUq QbUr QdLG Qagk QaRf QdP Qa3 Qzv QLQ Qqw.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->Yho start pl ->w2n YF<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->Ysb after msg bs ->
YOT after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
Yc4 after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth & ToDepth & EqDepth & ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyt after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(YaTl call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(YaTm written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Yacg head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(Y4X frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\Yc4 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)x /\Yc4 x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Ykn owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygk head Ymj sc ->
QJ.entry_call sc(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach Ymj sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\Yb5 20(Ykn owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q & Path)En Run Fin live(Old & J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YD u frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Ybum after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yacg head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:YZ y bs tx msg fence first owns).
{ exact(Yd4 y bs tx msg fence first(Ykn owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycy call b entry ->mapped entry ->
(forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Ycy=true)Inside));exact Key. }
assert(Child:YD x frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ sub bs tx msg fence first Kx /\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _(YkU ?field)_ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=Ykn owns selected in YKo f=true ->List.In f loop_readers ->
lreach Ygk head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(Ya53 f)key /\Yb5 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YbnG entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygk head Ymj sc ->P sc ->
lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key /\Ext key y /\Yb5 20(Ykn owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YbAK sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPL Path0)En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Ybyk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YboM head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y46 check[Ytu;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Ykn owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YD u frame)by(unfold YD;rewrite G;exact Active).
destruct(Yps f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Ybof head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YbBq f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->Yc4 x tx ->(live y0 /\Yc4 y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YaVJ _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yaig m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcG u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaN _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH & Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.

End ClearArea.
End QdLH.

Module QbZW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoW Qk6 QiF QhR QpE QdA QY Qa1 Qbj QaE Qaj Qc6 QbE Qa5 QQ QaQ Qcy Qai QaH QJ QiS Qp8 QaR5 QN QG Qay Q6b Qaw QT Qau Qb4U QaN QcL Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qcdl QcmV Qakp QaR5 Qbh.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QnE Qxc Qae QaG.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=
forall head x y,reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->Yq7 head(clock y) ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
YbHo(dec_clock x)y j ->YAz y base /\YDJ x y credit.

Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=
forall head,reached QG.entry_call start driver head ->lower<clock head ->
Yln(Qcy.YcY head).


 
Import Qbcy Qum Qaf.

 
Lemma ordinary_prefix_meter s(G:S->Prop)x cut:
live_history G s x ->cut<clock x ->YjL s cut G ->
forall Inv,YjL s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (YbqR G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries(s:S) :=
forall x,live_history G s x ->Yal Yap x=true ->lower+1<clock x ->
(forall Inv,YjL s(clock x-1)Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached QG.entry_call start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->Yagv x).
{ intros x(((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(Move:Yb0N start s(lower+1)G(YbL start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:YjL s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(YdSU s finish x out(YN _ _(proj1 M)_ _ Root)
RunDriver(YRY G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(YaH _ _ _ _(Ycf s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:Yq7 s(clock last-1)).
{ refine(Ydzr input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(YbqR G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YXL s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.

End ClearArea.
End QbZW.

Module Qb5N.
Import QgD Qa1o.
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
Import QbT QY QaE Qcy Qdp QahZ QkL Qlr Qlv QcY QN Qaq Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaZd.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YD s ev ->Yj s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\Yb5 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
YiM s msg owns /\
(YmQ(YcY s) ->Yob s bs msg(YcY s)) /\
YmD owns s.
Proof.
intros Ptr[(key & Low & High & Name)|(key & Name & A & Beyond & Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(Yd1T(YcY s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Yb5 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YA;rewrite(Ynn key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag)ev rec tail(X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(YcY s)e r Tag))as Eq.
injection Eq as ->.
apply YaLv;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import QaWp.
Import QbC QaA.
Import QaLx Qmk Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbZW Qcdl Qakp Qmk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwV QwJ QwE QwG Qu5 QdZ.
Import QbAU QZs QlT QdJ Qar QY8 Qgp QbAT QcmV Qadz Qady QmO.
Import Qa54 Qum QZC Qnw QaXe.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs(start s:S) :=
Yx0 s dir(w2n tx) /\Ybx s msg /\
Yau(YcY s) /\YI5 s dir /\
(forall ev,YD s ev ->Yj s ev 112=Word msg /\Ybf s ev msg /\Ybh s ev 16=0) /\
YepV s bs tx msg fence first /\
YqW start bs pl rows n bo arr tx log buf msg fence first(YcY s) /\
ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).

Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygo start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(Yarx s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (Yea s hp dir parts records zones b len \/YV index b len)).
destruct(Yc5J s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:YeO dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n Yy)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)
as(QueryW & Initial & Target).
assert(Stack:Yce(YcY s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold YD in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=Yao6 s(w2n tx)wide).
pose proof(YatF s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YC QG.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YB QG.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(YdJf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia)
(fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base
(conj(conj(proj1 W)(Yb8(YcY s)s eq_refl Links))
(registered_stack_frame(YcY s)s eq_refl Stack))Selected
(Yalg s(w2n tx)wide) (fun b len R=>proj1 R)Sizes
x(YRY _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygo start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~Yy1 s ->~YzB s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~Yy1 s /\~YzB s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.

End ClearArea.
End Qb5N.

Module Qcdn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qh0 Qn8 Quz Qn7 QZ QtA Qcn Qac QbW QmF QN Qaq Qar Qi4 QqW Qad Qcb QcX.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcH QlV QjB QeW QaG QaR.

Import Qos Qah Qa2 QU Ql8 ProtectedGlobal QalP QQ QY QdL Qan.
Import pan_commonProps.


Import Qaf8 QEJ QatL.
Import list.


Import QaHc Qaua Qbf QJ Qac Qab.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QY8 Qno Q98 Q3v QaA Qas QcP QbC Qbo QgK QaD.


Import Qv3.
Import Qa3u Qao Qag Qae.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer(s t:S)hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(YsX s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move(s t:S):mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yo;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.

End ClearArea.
End Qcdn.

Module QcN5.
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

Import HostMemory.
Import Qcdn QaE Qan3 QbXR Qah Qig Qqa QOE QZ.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Opaque evaluate Yi guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

 
















End Deposit.

End ClearArea.
End QcN5.

Module QcxS.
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

Import HostMemory.
Import SourceSemantics.
Import Qcdn QY8 Qa97 Qa9S Qai QaE Qc5 Qaj.

Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate Yi Yiv YCa.
Section Return.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.

 
Definition returned_creation_site(q:prog 64)(x:S):=
exists s ls rt fr mid,
caller_path(Yoz(strlit "process_message"))YeY s root entry /\
reached root entry YeY s /\
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt /\
let call:=set_locals ls(dec_clock s)in
Ya call(strlit "msg")msg /\
evaluate(Ycl,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid /\P mid /\
reached Yiv(set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))q x.

Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(Yoz(strlit "process_message"))YeY s root entry ->
reached root entry YeY s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ycl,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,YJ q(strlit "state_restore")args ->
reached root entry q s ->returned_creation_site q s ->P s ->QJ.entry_call s(strlit "state_restore")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->
YJ q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->
YD s child ->YG child ->
QJ.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z).

End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit(start:S)lower entry last v bs arr tx msg fence first packet:
mapped start ->base_addr start=n2w sourceBase ->Yhq entry(strlit "evm_empty") ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start root entry ->
evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->
Ya entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg(Process & Restore & Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(YaN _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(YgP _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(Yjy _ _ _ _ _ Path _ _ Eval)as(u & FinalEval & Close);rewrite Run in FinalEval;injection FinalEval as <-.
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
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:YG fr).
{ refine(QA5.YbmS start _ mid _ fr lower Map _
_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Inside)Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia)Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia)Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached Yiv en q x ->
returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,YJ q(strlit "state_restore")args ->
YcC Yiv en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(Yn _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V(TailSite q x Hit)Ps Ent E Flow
(Timed _ _ _ _(YbQ _ _ _ _ _ _ _ _ _ V Here Ent)E)). }
assert(Discard:YdX Yiv en P Yak3).
{ unfold Yak3.
refine(YZN Yiv en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[YsS YeM local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached Yiv en YCa x ->
P x /\QaE.YD x fr ->Ya x(strlit "msg")msg ->
evaluate(YCa,x)=(r,out) ->YaU r ->P out /\QaE.YD out fr).
{ apply YhrF;[exact Me|exact Fr|exact(Yqg _ _ _ _ _ InTail Empty)|exact same|exact Move|
exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(Yn _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> & Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr(Ydvn u p ls0 rt0 msg(YN _ _(proj1 M)_ _ V)Bound Enter0)
Here V(TailSite q u Visit)Previous Active Fr Enter0 Exec Flow(Timed _ _ _ _(YbQ _ _ _ _ _ _ _ _ _ V Here Enter0)Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YdMc Yiv en P fr msg Me same(exit_ev start bs arr tx msg fence first packet)Catch
Discard
en _ last_(reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.

End ClearArea.
End QcxS.

Module QcN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QbC QG7 QaV QQ QcQ Qab Qd7 Qao QJ Qbkc QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import QbUH QuV QdI Qac Qaa Qbv.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.

Definition creation_undo_rows(s:S)bs arr tx msg fence first:=
Yau s /\exists log0,cache_journal_clear s bs arr tx log0 /\
exists pl rows n bo buf address floor,YbH bs tx log0 bo arr floor /\
YjE s bs pl rows n bo arr tx first log0(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Theorem creation_undo_cache(start s z:S)bs arr tx msg fence first packet args body ls rt r:
mapped s ->QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->Yaf r ->
process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->
FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
creation_undo_rows call bs arr tx msg fence first) ->
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcG s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z rv Eq Ev)as ->.
exact(process_exit_frame start call(empty_locals call)bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links & log0 & Clear & pl & rows & n & bo & buf & address & floor & Bounds & prior & Roll & Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.

End ClearArea.
End QcN6.

Module QcN7.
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

Import HostMemory.
Import Qcdn QcN5 QcxS QcN6 QaE Qc5 QaoO QOE Qah Qig Qa3u QaR Qv3.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Local Example finish_body:Ym9(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Writers.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.









End Writers.

End ClearArea.
End QcN7.

Module QcN8.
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

Import HostMemory.
Import Qcdn QcN5 QcxS QcN6 QaE Qc5 QaoO QOE Qah Qig Qa3u QaR Qv3.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QbC QcN7 QcmU QMf Qno QcU QaA Qas QcC QdI QdZ Qu5 QhK Qaz Qan Qai Qaj.
Import Qbmb QHW QgD.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=
Yau s /\Yo9 s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.



End Inputs.

 






End ClearArea.
End QcN8.

Module Qc9N.
Import QAv QcC.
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
Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QaT2 QMf QbAV Qakp Qa3u Qah Qig.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb5M Qcdn QY8 QcN8 QHW Qno QlV Qac Qas Qiv Q4W QaGj.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition install_key(s:S):=exists key wide,Yj s msg 32=Word key /\
YZ s bs tx msg fence first wide /\Yb5 20 wide key.

Lemma install_cache(s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
YmE s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_ & w & kb & X & _ & item & addr & inner & (Place & Prefix) & Gap & Sep & _).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(YDR s w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))).
Qed.

Theorem root_deposit(entry last:S)child r:
mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
YD entry child ->YG child ->
Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->
install_key entry ->Yau entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms(key & wide & Cell & Tables & Query)Links Publish Run Flow Time(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Ya6E entry last child msg ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YaON c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(YXx entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Gap & Fits & _).
unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
unfold Yj in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:YWk bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YEO entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaN _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(YsY entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:Yx last=Yx y)by(rewrite <-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top(YP _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+ rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YbDM entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(YgJ entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qc9N.

Module QdLI.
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

Import HostMemory.
Import Qcdn QcN5 QcxS QcN6 QaE Qc5 QaoO QOE Qah Qig Qa3u QaR Qv3.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbC QcN7 QcmU QMf Qno QcU QaA Qas QcC QdI QdZ Qu5 QhK Qaz Qan Qai Qaj.
Import Qbmb QHW QgD.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=
Yau s /\Yo9 s bs pl rows n bo arr tx log buf msg fence first.
Import QcN8 QaJ1 Qbbh QaGj Qai Qaj.

Import Qai3 Qa1r Qc9N Qb5M Qakp Qau.
Local Example root_finish_fn:Ym9(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables(pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result(process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(Yoz(strlit "process_message"))YeY s root entry ->
reached root entry YeY s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ycl,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid /\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start root entry ->
YbH bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry(Yh guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result(fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid /\Data mid /\YG fr /\Yl en=Yl mid /\
Ya en(strlit "child")fr /\reached Yiv en q x).
{ intros q x Origin.
destruct Origin as(s & ls & rt & fr & mid & Path & At & Enter & Name & Run & Cut & _ & Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(YbQ root entry YeY s _ _ Ycl ls rt At
ltac:(split;reflexivity)Enter)as Visit.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:YG fr).
{ refine(QA5.YbmS start _ mid _ fr lower M Base
_ _(or_introl eq_refl)Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia)Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia)Sy A). }
pose proof(YP _ _ _ _ Run(path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Named:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))Enter E Flow Cache _).
intros rv -> Exec Diff.
destruct(Origin q x Site)as(mid & en & fr & Mm & (Live & _) & Fr & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
assert(Mk:Yatj q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as(-> & _);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(Yax2 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live)q x Tail Mk)as Init.
destruct(Yax2 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x(set_locals ls(dec_clock x))eq_refl Init)as(L & Bag).
exact(YfLn _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid & en & fr & Mm & Data0 & Frame & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> & Ch & Ex).
assert(Act:YD x fr).
{ change(YD(Yl x)fr);rewrite Ex;unfold YD.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaE.YD x child)in Active;unfold QaE.YD in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in *.
assert(Fc:Yl call=Yl(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(Yl x=Yl(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(Yl(set_global(strlit "ev")(ValWord fr)(Yl en))=
Yl(set_global(strlit "ev")(ValWord fr)(Yl mid)));now rewrite Eq. }
destruct(YcQu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre & Reg & Key).
pose proof(YbQ root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame(Yets x _ ls rt fr(proj1 Mx)Ch Enter)Nm Key(proj1 Pre)
(Publish call Visit)E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.

End ClearArea.
End QdLI.

Module QdLJ.
Import QcH Qag.
Import QT.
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
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QUf Qh5 Qah Qba QgF QeH QGI QaR.

Import alignment.

Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import Qaq QbM.
Open Scope N_scope.


Import Qbcx QY8 Qaua QaG9 QyV Qbsu.
Import QT QhK QbSC QbfX QJX QBH Q4L QbK QbF Ql8 QqR QajC QaZ QaBj QEM.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import QcmQ Qc9s Qaf8 QcN7 QcN8 Qno QJ Qac Qab.
Import QHW Qof QgD QcC QaD.
Import QCk.
Import QaKQ.
Definition creation_watch(msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
YA msg 176 a \/
(w2n log+YH<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\YA b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall route last packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key YqZ ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybe entry YdI route ->registered route ->
YmE route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>YmE s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route)in
QJ.entry_call route(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt ->
reached create_branch route(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(YuK tx log fence mid /\YCG mid bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid /\Yau mid /\Yo9 mid bs pl rows n bo arr tx log buf msg fence first /\cold mid /\exit mid /\(forall w q,YaA mid w q ->YaA route w q)) /\
(forall en mid val,reached create_branch route(Yh guestFn_process_create_message)en ->
evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->Ya en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,YaA en w q ->YaA route w q) ->(YuK tx log fence en /\YCG en bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->Yau en ->Yo9 en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init(Deploy & Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s /\YmE s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,Yl v=Yl u ->Q0 u ->Q0 v).
{ intros u v E(T & C);split.
- exact(YfV u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,YaA s w q ->YaA route w q) /\Q0 s /\(YuK tx log fence s /\YCG s bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\Yau s /\Yo9 s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(Back & T & (Fees & J & Same) & Ln & w & kb & X & Pack).
split.
{ intros a q Z;exact(Back a q(Yqb v u a q Z(f_equal Yx(eq_sym E))
(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal(@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj(F0 u v E T)(conj(conj(YKM _ _ _ u v E Fees)(conj(Ybdj u v bs tx log msg fence first owns E J)SameV))(conj(Yb8 u v E Ln)_))).
exists w,kb,X;exact(Y9l u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 Ytt);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Ybp3 route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
change(P last).
refine(YdpS route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(Ydpp route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+ intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl(conj Reg Cold))) (proj2(F0 route en eq_refl(conj Reg Cold)))Live)as(J & R & Ln & Bag & C & L & Back).
refine(conj L(conj(conj Back(conj(conj R C)(conj J(conj Ln Bag))))_)).
refine(YsF _ en z _(strlit "evm_empty")_ Ex).
exact(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D
(Yn _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+ intros en z v To Ex T Name(Back & (R & C) & J & Ln & Bag)Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg)R C Live Back J Ln Bag).
+ intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To)Output Room(or_intror(conj eq_refl E))Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To)Output Room(or_introl eq_refl)Ex Live).
Qed.

End ClearArea.
End QdLJ.

Module QdLK.
Import QcH Qf3.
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
Import Qiq Qig Qas QT Qah QOH QdI QMJ Qau Qax Qan Qaj Qba Qlj Qdj QcS QQ Qcs Qbt Qai QcL Qf9 Qaf QJ Qcn QaHb QarU QP7 QaMr Qayk Qiv QhK Qaa QiO QN QG Qjv QcC QhV.
Import QRz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qkh QcH Qh0 Qf3 Qas Qp7 QoU Qac QgK Qo7 Qi0 QaH9 QeX Qad.
Open Scope N_scope.


Import Q2T Qno Qaf8 QlV Qb9 QaR Qar Qaq Qaz QaD Qh5.

Import QbAM Ql0 QjB Q4W QaA QHW.

Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->Yau s ->Ybt s log ->
Y0W s bs tx msg fence first owns ->Yyg s msg ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
YZ t bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
(forall v q,YaA t v q ->YaA s v q).
Proof.
intros D start(site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later)U P Run Time Sponge Links(J & _)
((key & extra & Name & Group & Query) & Cell)Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YaeU start _(proj1 M)Wrapper)as(st & Init & From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yec st p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD).
{ intros p u Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3z input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y3A input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(Yap2 input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(Yu5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al & Low).
pose proof(Y31 s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:YaAK(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(YkX YaAK start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M(Qau.Yad _ _ _ D)U P Ob(Yn _ _ _ _ _ _ Wrapper Later)ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
intros stop Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp & Pin).
pose proof(proj2(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(Ydro stamp X ws kb Yec st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(YDR t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Yma ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(YhY t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End QdLK.

Module QdLL.
Import QcH Qf3.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QT QU QMJ QbC Qan QhX Qai Qdp QJ QHW QUl QhK QaR QN QG QdZ QcC.
Import QVf QQ Qaj Qab.
Import Q9P QajF QfN QfW QakR Qaa Qao Qaf QZ QY QafO QcU Qaq Qad.
Import QbAM QOH QdI Qiv.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.

Import QdLK Qno QfR.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Y0W en bs tx msg fence first owns ->
Ybt en log ->Yyg en msg ->
wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->Yau en ->Yo9 en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid /\Yau mid /\Yo9 mid bs pl rows n bo arr tx log buf msg fence first /\
YmE mid bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start mid bs arr tx msg fence first packet /\
(forall v q,YaA mid v q ->YaA en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Protect:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)
by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yau mid /\Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(Ya7g _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_
(Y8t _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y5g _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YA;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
* apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln & (Wide & Reg) & _).
pose proof(Yd8 mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world & kb & X & Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle & Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.

End ClearArea.
End QdLL.

Module QdLM.
Import QcH Qf3.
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
Import Qadd QbL QhC QaJT Qas QY QT QU QMa QdI QMJ QaFI Qarq Qiu Qan Qaj QaD QaM QQ QcQ Qdy Qbt Qab Qai QajW QjK QJ QaX7 Qa5T Qof QP7 QaMr Qayk Qiv Qw4 QCk QhK Qaa QN QdY QG Qaz QcC.
Import QRz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YsS(strlit "increment_nonce")[Var Local(strlit "target")])YeY).

Import QoC Ql0.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
Ya entry(strlit "msg")msg ->YCG entry bs tx log msg fence first owns ->
Yau entry ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+59<=w2n tx ->w2n YF<=w2n bs ->
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
lower<=clock s ->
Yds stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
Yds stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site & l & v & Seen & Bound & _ & _ & _ & _ & Later)Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YaeU start _(proj1 Map)Wrapper)as(st & Init & From).
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(Yamr entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qiu.Yyr creation_body entry _ YeY s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qiu.Yyr creation_body entry _ YeY s _ YeY marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qarq.YTA _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(YaNf entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:Yj entry msg 32=Word key)by(unfold Yj in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(Y31 z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yds stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YzH stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(YGe entry z Data Dom Byte Links)as W.
pose proof(Yu5 z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y35 z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(Ync z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(Ycj3 stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YQZ en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(Yb2 en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y35 m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(YdY _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(Ync fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(YlK creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(Ydin stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qac Qf3 Q2T Qno QY8 Qaf8 QlV Qb9 QaR Qar Qaq Qaz QaD Qh5.

Import QbAM Ql0 QjB Q4W QaA QHW.


 
Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
Ya entry(strlit "msg")msg ->YCG entry bs tx log msg fence first owns ->
Yau entry ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+59<=w2n tx ->w2n YF<=w2n bs ->
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
lower<=clock s ->
Yl call=Yl s ->
Yo9 entry bs pl rows n bo arr tx log buf msg fence first ->
YZ call bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
Yo9 call bs pl rows n bo arr tx log buf msg fence first /\
YmE call bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start call bs arr tx msg fence first packet /\
(forall v q,YaA call v q ->YaA entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws & kb & X & Old)Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp & Pin).
pose proof(proj2(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(YDR call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Yma ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(YhY call bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End QdLM.

Module Qc9O.
Import QfR.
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
Import Qig QhC Qas QT Qah QU Qan Qaj Qba QaD Qlj Qdj QQ Qcs Qbt Qai Qaf QJ Qcn QP7 Qcxd Qayk Qiv QhK Qaa QiO QaR QN QG Qaz QcC QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q2T Qno Qaf8 QlV Qb9 QaR Qar Qaq Qaz QaD Qh5.

Import QbAM Ql0 QjB Q4W QaA QHW.

Import Qf3.
Import QcH.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n bs ->
w2n(YE bs)+59<=w2n tx ->Yau s ->
Yb4 s bs tx msg fence first key ->Ya s(strlit "addr")key ->
YZ t bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
Yo9 s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
Yo9 t bs pl rows n bo arr tx log buf msg fence first /\
(forall w q,YaA t w q ->YaA s w q).
Proof.
intros D start(site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span
(ws & kb & X & _ & item & address & L & Place & Loc & JGap' & Empty & Rows & Sep)
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew & Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YaeU start _(proj1 M)Wrapper)as(st & Init & From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yec st p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD).
{ intros p u Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3z input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y3A input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(Yu5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(YkJ s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx & Bl).
destruct(YdMK input ctxt s0 k lower Yec st s t bs pl rows n bo arr tx first log
(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P
(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT & RowsT).
assert(Bag:Yo9 t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(Yd8 t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+ intros b len Bad;contradiction.
+ intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed & Prefix).
pose proof(YDR t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/Yma ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(YhY t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End Qc9O.

Module QdLN.
Import QaYb.
Import QaD.
Import QAv QHW QRz QgD Qiv Qj8.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Import QaWp QbLd QbnQ Qbr1 Q7X Qan3 QZ QY QyV Qah.
Import QaKQ.

Section Creation.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)YYZ)YqZ=true.
Proof. vm_compute;reflexivity. Qed.


 
Import QcH Qf3.
Lemma creation_read_suffix raised(s t:S)child ret:
YG child ->mapped s ->YD s child ->
evaluate(YYZ,s)=(Ydq raised ret,t) ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
owns(n2w 88)(w2n bs+80-88) ->
live_child_cache s ->transfer_fields s msg tx fence child owns ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
owns fence(w2n first-w2n fence) ->YuK tx log fence s ->
Yau s ->Yo9 s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,YaA t v q ->YaA s v q) /\
(live_child_cache t /\transfer_fields t msg tx fence child owns) /\
YuK tx log fence t /\Yau t /\Yo9 t bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->Yj t msg i=Yj s msg i) /\
forall a,Y5c tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix((Group & Cat) & Cold & Cache) (Rows & Link & Src & Dst)BL LX Fence Fees Links(w & kb & X & Bundle).
pose proof Group as(hp & os & fs & warm & H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
set(Q:=fun x:S=>Yo x hp /\memaddrs x=memaddrs s /\be x=be s /\
Yj x child 112=Word msg /\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(YbpW Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P & Dom & Byte & Child & K).
unfold Q,Yo,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x(P & _);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ Cells(P' & Dom & Byte & Child & K).
unfold Yo in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+ unfold Yj;rewrite(Cells _(YZP child Fr));exact Child.
+ intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P & D & B & L & Keep).
assert(Keys:forall k,List.In k YqZ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 5)YYZ
(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world & item & _ & Place & Before & _).
pose proof(Fits _ _ Prefix)as(_ & _ & Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys(strlit "ws")ltac:(cbn;tauto))Before Place)as(Z & _).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Q99.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX(Keys _(or_introl eq_refl))Fees)|].
split;[exact(YsY s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(YaaZ s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A(conj(N.le_refl _)Max)D B Keys BL LX(fun a _=>Keep a)Bundle).
- split.
+ intros i Fit;pose proof(Fits _ _ Owned);unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+ intros a(_ & Hi & _);apply Keep;destruct Group as(_ & _ & _ & _ & _ & _ & _ & _ & BT & FM & _);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+ refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room F _ _).
all:exact(YbD _ _(Ybw _ 5)YYZ
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
+ exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Keys(strlit "ws")ltac:(cbn;tauto))Cold Cache).
- refine(conj(YNQ s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold Yj;rewrite Keep;
[exact Sa|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite Yq by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.

End ClearArea.
End QdLN.

Module QdLO.
Import QaYb.
Import Qu5.
Import Qlr Qkv Qcy QcY.
Import QOH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau Qbg QaE Qaj QaM QQ QcQ QaQ Qdy QdH Qfc Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QbLb QRQ QAv QIZ QcU Qic QHV QhK Qcx Qft Qaa QMA QN QG QdE Qad Qbo Qbl QcC.
Import Qbxw.
Import Qwd Qbr1 QUl QVf QdZ Qan QaA QbC Qas QaI QavA QaR Qaq QkL QbP2 QbgW Qcj Qagy QbLc QZ QbKG Qj7 Qbj0 QabH Qdd QW1 Q7X QbHV QdI.
Import Qc9O QaMr QaPB Qakp QHW QaD Qap Qdp QfU Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcH.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached QG.entry_call start YaX depth ->
reached YaX depth pre x ->YdS cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->YG frame ->
evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya x(strlit "addr")key ->Yb5 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->
Yau x ->Yo9 x bs pl rows n bo arr tx log buf msg fence first ->
live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,YaA fin w q ->YaA x w q) /\
(live fin /\transfer_fields fin msg tx fence frame owns) /\
Yau fin /\Yo9 fin bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->Yj fin msg i=Yj x msg i) /\
forall a,Y5c tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag(R & Cold & Cache) (Q & Link & Src & Dst).
pose proof(Yn _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & A & Max & BT & TF & FM & MF & _).
set(watch:=fun a=>Qaq.YA msg 176 a \/Y5c tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo & Hi & _)];lia. }
assert(Inside:forall a,YA msg 176 a ->YA fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YA;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len /\YA b len a).
{ intros a[A0|(_ & _ & SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub
Save Name Query)as Updates.
destruct(Ya7g _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates
(Y8t _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf & Rf & Kf).

destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia)KeyEnd W
(Y31 x bs tx msg fence first owns key(proj1 R)Al Low Query)Name
(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf & Pf & BagF & Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yj fin msg i=Yj x msg i).
{ intros i Fit;unfold Yj;apply Kf;left;unfold YA.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl))ProofBatch0118.QavA.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room
(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }

split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F & Top & _);change(w2n frame+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb);split.
+ exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+ exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.

End ClearArea.
End QdLO.

Module QdLP.
Import QaYb.
Import Qu5.
Import Qlr Qkv Qcy QcY.
Import QOH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau Qbg QaE Qaj QaM QQ QcQ QaQ Qdy QdH Qfc Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QbLb QRQ QAv QIZ QcU Qic QHV QhK Qcx Qft Qaa QMA QN QG QdE Qad Qbo Qbl QcC.
Import Qbxw.
Import Qwd Qbr1 QUl QVf QdZ Qan QaA QbC Qas QaI QavA QaR Qaq QkL QbP2 QbgW Qcj Qagy QbLc QZ QbKG Qj7 Qbj0 QabH Qdd QW1 Q7X QbHV QdI.
Import Qc9O QaMr QaPB Qakp QHW QaD Qap Qdp QfU Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QaWp QdLN QdLO Qof QbnQ QPE Qah QaQ QY8.
Import QbLd.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YEu(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yl v=Yl u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YD u child ->
evaluate(YYZ,u)=(Ydq raised rv,v) ->P v.

Theorem creation_dispatch_entry raised(s t:T)msg key ret:
mapped s ->YD s child ->Yaj s child 112 msg ->
Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->
evaluate(YaF,s)=(Ydq raised ret,t) ->P s ->
(forall en fin v,reached YaF s(Yh guestFn_get_pre_state_account)en ->
Yl en=Yl s ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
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
etransitivity;[exact(YbD _ _(@Yms HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import QaKQ QbuY.

Import QcH.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
wrapper_packet_origin start lower YaX depth msg packet ->
reached QG.entry_call start YaX depth ->YdS cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->YG frame ->
evaluate(YaX,depth)=(Ydq raised v,finish) ->lower<=clock finish ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YD depth frame ->Yj depth msg 8=Word fence ->Yj depth fence 152=Word(n2w 0) ->
Yj depth msg 24=Word(n2w 0) ->Yyg depth msg ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->YuK tx log fence depth ->
Yau depth ->Yo9 depth bs pl rows n bo arr tx log buf msg fence first ->
live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,YaA finish w q ->YaA depth w q) /\
(live finish /\transfer_fields finish msg tx fence frame owns) /\
YuK tx log fence finish /\Yau finish /\Yo9 finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y5c tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_ & Link & _ & key & Addr & Query).
destruct(Place key Addr)as(Al & Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,YaA s w q ->YaA depth w q) /\
(live s /\transfer_fields s msg tx fence frame owns) /\
YuK tx log fence s /\Yau s /\Yo9 s bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->Yj s msg i=Yj depth msg i) /\
forall a,Y5c tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Back & (L & F) & Fee & C & (w & kb & X & Bundle) & Keep & Band);split.
{ intros vv q Z;apply Back;exact(Yqb b a vv q Z
(f_equal Yx(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YKM _ _ _ a b E Fee)|].
split;[exact(Yb8 a b E C)|split].
- exists w,kb,X;exact(Y9l a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yj;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(YbAj a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix
(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)
(f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YO5 raised depth finish frame msg fence v(proj1 Md)Active
(Yca depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)
as(dispatch & ended & rv & ToBody & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back & (L & F) & Fee & C & B & Words & Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev & Next & Ft & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Yca dispatch frame 112 Ms Rec ltac:(lia)eq_refl)
(eq_trans(f_equal(fun x=>Yj x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yj x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yj x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back & (L & F) & Fee & C & B & Words & Band).
pose proof(Yn _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaN _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C0 & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor(Qu5.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(Yn _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low
C B L F)as(Rev & Next & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.

End ClearArea.
End QdLP.

Module QcxT.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Import Ast HostMemory.
Import SourceSemantics.
Import Qavm Qje QHW Qeo Qe6 Qfg Qfm Qai QbA QJ QaQ QG Qaa Qcy Qdp QaR QOH QlT QIR QgD Qaq.

Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbLe Qb5N QaXf QbEb Qec QQ Qaf Qcx QaPB Qakp QbZW Qgp Qnw QMY Qno QaE Qcj Qbh Qaz QIR QcC Qht Qae QaKm QAr.

Theorem creation_reservation input ctxt s0 k cut(entry after head finish:S)rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->
w2n msg+176<=w2n packet ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybt head log ->
Ybx entry msg ->
(forall a,YA msg 176 a ->memory after a=memory entry a) ->
Yyg after msg ->transfer_fields after msg tx fence child owns ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->
ordinary_range_roots start(cut+1) ->ordinary_range_debits start(cut+1) ->
Yep tx log head ->YoW head tx fence ->
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) ->
Yx0 head dir(w2n tx) ->YI5 head dir ->
YD head child ->Yj head child 112=Word msg ->Ybf head child msg ->
Yj head child 16=Word(n2w 0) ->
ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields
((Tables & _) & Cold & _)Roots Debits(Links & Journal)Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut(N.le_refl _))as(Setters & Auth & Transfers & _).
destruct(YcH _ _ _ U P)as(Up & Sp).
pose proof(YdSX head finish rv(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Run)as Ticks.
destruct(YfJ5 entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia)Warm Keep Words Placement(proj2(proj2(proj2 Fields)))Tables)
as(Order & Place & key & Name & Query & Owned).
assert(Low:w2n bs<=w2n Yy).
{ destruct Tables as(hp & _ & _ & _ & _ & _ & Bound & Before & After & Fm & Mf & Top & _);lia. }
pose proof(Yd3H head bs pl rows n bo arr tx log buf msg fence first Base
(YlI bs Low)LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj(Yb8 head(YcY head)eq_refl Links)
(conj Cache(conj _(conj _(conj _(conj Roots Debits)))))))).
- intros ev E;unfold YD in E,Active;rewrite Active in E;injection E as <-.
split;[exact Handle|split;[exact Child|unfold Ybh;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world & kb & X & Bundle).
refine(Ycwv input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp(QjQ.YiU _ _ Setters)Auth(Y2t start cut(cut+1)ltac:(lia)Transfers)ltac:(lia)_).
intros Root Fields2;exact(YczL head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.

End ClearArea.
End QcxT.

Module QbZX.
Import QaYb.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Import Ast HostMemory.
Import SourceSemantics.
Import Qavm Qje QHW Qeo Qe6 Qfg Qfm Qai QbA QJ QaQ QG Qaa Qcy Qdp QaR QOH QlT QIR QgD Qaq.
Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbLe Qb5N QaXf QbEb Qec QQ Qaf Qcx QaPB Qakp QbZW Qgp Qnw QMY Qno QaE Qcj Qbh Qaz QIR QcC Qht Qae.


Import QcxT Qft Qady Qadz QHV QIZ Qjn QdH QaWp.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaKQ.
Import QcH.
Definition creation_prepared(after:S)msg tx log fence frame wide(post:S):=
YuK tx log fence post /\transfer_fields post msg tx fence frame wide /\
(forall i,i+8<=176 ->Yj post msg i=Yj after msg i) /\
(forall w q,YaA post w q ->YaA after w q) /\
forall a,Y5c tx log wide a ->memory post a=memory after a.
Section Sites.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
 
Definition replay_sites_for(ready:S->Prop)msg tx log buf dir floor fence first packet stop owns(after last:S) (frame:word 64):=
let live:=Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->~Yy1 head ->~YzB head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).

Definition child_replay_sites:=replay_sites_for(fun _=>True).
End Sites.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
Yep tx log head /\YoW head tx fence /\
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) /\
(~Yy1 head ->~YzB head ->
Yx0 head dir(w2n tx) /\YI5 head dir /\
YD head frame /\Yj head frame 112=Word msg /\Ybf head frame msg /\
Yj head frame 16=Word(n2w 0)).

Theorem creation_replay_from_heads input ctxt s0 k(entry:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->
w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall p s,reached Yax after p s ->Ybt s log) ->
Ybx entry msg ->
(forall a,YA msg 176 a ->memory after a=memory entry a) ->
Yyg after msg ->transfer_fields after msg tx fence frame wide ->
creation_launch_facts ->
replay_sites_for start lower bo arr pl rows n bs ws(creation_prepared after msg tx log fence frame wide)msg tx log buf dir floor fence first packet stop wide after last frame /\
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
Yy1 head \/YzB head ->
Yep tx log head /\YoW head tx fence /\Yj head msg 32=Yj after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee & Untouched & Words & More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit & Cache & Ev & Handle & Link & Height).
pose proof(Yn _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite <-Init in Step.
exact(Step(Yn _ _ _ _ _ _ Root ToHead)U P Seeds Run Cut Room Base BL LX(Names _ _ ToHead)
Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.

End ClearArea.
End QbZX.

Module QdLQ.
Import QaYb.
Import Qcxc.
Import QKV QsF.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.
Import Qb5L QwC.
Import QbP9 QaA Qas Qaz.
Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.
Import QaWp QdLP Qw4 QHW QOH QabH Qdd Qadd Qan QdZ.
Import QbZX QaKQ QbH0.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Import QcH.
Theorem creation_child_return(Post:S->Prop)input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->YbH bs tx log bo arr floor ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall z,reached Yax after(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->
mapped after ->Ya after(strlit "msg")msg ->YD after frame ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->
w2n packet+96<=w2n stop ->Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YE bs)+59<=w2n tx ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Yj after msg 8=Word fence ->Yj after fence 152=Word(n2w 0) ->
Yj after msg 24=Word(n2w 0) ->Yyg after msg ->
Yau after ->Yo9 after bs pl rows n bo arr tx log buf msg fence first ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->YuK tx log fence after ->
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
(forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->
Yau x ->Yo9 x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k Yb83 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Done t ->Post t) ->
Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields
Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(Yn _ _ _ _ _ _ To R)) (Yn _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live(proj1(proj2 Ready))PostFrame(PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL & LB & BA & AX & AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->Yx y=Yx x ->
memaddrs y=memaddrs x ->be y=be x ->YuK tx log fence x ->YuK tx log fence y).
{ intros x y L Eq Dm B(F & St);exact(same_journal bs msg tx log fence first owns ltac:(lia)x y
(proj1(proj1 L))Fence Eq Dm B F St). }
destruct(Ybkr after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold YD;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same(YbN _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Initial).
+ split;[exact(KeepFee after post Initial Same(YbN _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)FeeA)|].
split.
2:{ split;[intros i _;unfold Yj;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(Yqb post after w q Z(eq_sym Same)
(eq_sym(YbN _ _ _ _ At))(eq_sym(Qbg.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same(YbN _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Fields).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaN _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
destruct Layout0 as(_ & _ & rec & NameRec & Gap).
destruct(YFU start depth(proj1 M0)RootDepth)as(_ & current & NameCur & Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as <-.
assert(AtDepth:wrapper_packet_origin start lower YaX depth msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:Yo9 depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w & kb & X & Old);exists w,kb,X.
exact(YCr after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)
(conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq))))Old). }
assert(Gf0:(forall w q,YaA finish w q ->YaA depth w q) /\
(live_child_cache finish /\transfer_fields finish msg tx fence frame owns) /\
YuK tx log fence finish /\Yau finish /\Yo9 finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y5c tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
depth finish raised v frame(w2n rec)D)as Step.
rewrite <-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia)KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia)Room Span Cover
_ _ _ _ _ BK KL(KeepFee after depth Initial Eq Dom Byte FeeA) (YGe after depth Eq Dom Byte Links)BagD
(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YD;now rewrite Gl0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- exact(YKz after depth msg ltac:(unfold Yj;now rewrite Mem0)Placement). }
destruct Gf0 as(Back & (Gf & Ff) & FeeF & LinksF & BagF & BankF & BandF).
assert(Live:YD finish frame).
{ unfold YD;rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(YaN _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YD handler frame)by(unfold YD;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(Yzg handler))as[Yes|No].
* destruct(YcH _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(Yn _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(Yad _ _ _ D)).
assert(Saved:YaZL handler handler msg).
{ destruct SavedBank as(bank & Local & Cell);exists bank;split;[exact Local|].
change(Yj(Yl handler)msg 48=Word bank);rewrite Same.
change(Yj finish msg 48=Word bank);rewrite(BankF 48 ltac:(lia)).
unfold Yj;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp & os & fs & ws0 & Ptr & Al & Max & _).
destruct(YgnQ start handler done lower frame msg _ hp
M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed & Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF(path_mapped _ _ _ _ M AtHandler)Same Framed Keeps
(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M Base Up Sp AtHandler TimeH Rec L N Yes Handler(proj2(proj2 Current)))).
* assert(Auth:~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(Yaq1 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold YD;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room(YP _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbN _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(YbN _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(Yqb depth after w q(Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(Yqb post finish w q Z(eq_sym Same)_ _).
- rewrite Df,Dom;exact(eq_sym(YbN _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbg.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity(Yj finish msg i);[unfold Yj;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold Yj;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(YbN _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End Tail.

End ClearArea.
End QdLQ.

Module QdLR.
Import Qa52 QaHa QAa.
Import QU QN.
Import QaK Qa1 QJ Qab.
Import QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import QaWp Qakp Qig Qa3u.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbAT.

Import QbiH QbAU Qcw Qdi Qep Qh8 QyC QaRe Q43 Qdu.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(Ygf,Ya2(dec_clock x))=(None,a) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
evaluate(YfB,ep)=(None,b) ->
eval(YcP(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeV(strlit "go") (Ygf,Ya2(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeV(strlit "go") (Qep.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeV(strlit "go") (YfB,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcP(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcP;cbn[set_locals locals];rewrite Ya8p;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgK(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



 
Definition terminal_sites(s:S)(Result:S->Prop):=
forall pre a b ep,QbE.driver_prefix s pre ->live_history G s pre ->
Yal Yap pre=true ->lower+1<=clock pre ->G pre ->
reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
Yl a=Yl pre ->G a ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
evaluate(YoH,ep)=(None,b) ->Result b.

Theorem ordinary_terminal(s t:S)rv(Result:S->Prop):
mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
(forall x y,Yl y=Yl x ->Result x ->Result y) ->
terminal_sites s Result ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init(Finish & Other)Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(Yhhr G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j(pre & Prefix & History & On0 & ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeF _ On0)as(w & _ & _ & Pos);lia. }
destruct(YaOu driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & Sel & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:Ydx G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
split.
+ intro Off.
destruct(YafT mid fin Done0 End)as(ep & _ & Epi & [(_ & Root)|(_ & _ & Arm)]).
* eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above(Lf(dec_clock pre)pre eq_refl Before)Site Done0 Frame(Lf _ _ Frame Before)End Cut Epi Root).
* rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(YeF _ On0)as(w & Test & NZ & _);rewrite Off in Test;injection Test as <-;contradiction NZ;reflexivity.
+ destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop & Z)|Next].
* intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
* intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(Yc6w s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Yer a op /\Yce a))as[(Test & ev & rec & Fr & Low & Gap & St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YgJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=Yjq(dec_clock pre)out pc)in *.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,Yjq.
do 3(rewrite Ycq3 by discriminate).
rewrite(YajK(strlit "go")Yz eq_refl _ _ _ Body Logic.I).
unfold a;cbn[Ybj Ya2 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yap=eval pre Yap)by(unfold Yap;cbn[eval];now rewrite Go).

destruct(YeF _ On0)as(w & Test & NZ & _);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.

End ClearArea.
End QdLR.

Module Qc9P.
Import Qa52 QaHa QAa.
Import QU QN.
Import QaK Qa1 QJ Qab.
Import QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import QaWp Qakp Qig Qa3u.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbAT.

Import QbiH QbAU Qcw Qdi Qep Qh8 QyC QaRe Q43 Qdu.

Import QdLR Qbkd Qai3 Qc9N QaGj QcmV Qus QmO Qi0 QkL QjU Qje Qcdl QHF Qas QaA QbC QdI Qaz QY Qb8 Qcc.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbH bs tx log bo arr floor.

Lemma root_return_frame(s t:S):Yl t=Yl s ->Data s ->Data t.
Proof.
intros Frame(Pre & R & key & wide & Cell & T & Query).
split;[exact(Yax2 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Frame:memory t=memory s)|].
exact(conj(Yui s t bs tx msg fence first wide Frame T)Query).
Qed.

Definition last_target(s:S):=
forall pre a b ep,QbE.driver_prefix s pre ->live_history G s pre ->
Yal Yap pre=true ->lower+1<=clock pre ->G pre ->
reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
Yl a=Yl pre ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
evaluate(YoH,ep)=(None,b) ->
exists key,Yj s msg 32=panSem.Word key /\Yj pre msg 32=panSem.Word key.

Lemma terminal_from_heads(s:S):
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base(Heads & _)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key & HeadWord & Now).
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(Yd1Y bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
ep b(YP _ _ _ _ Epi Ma)Owned Room Root _).
refine(Yhhq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
a ep((ev,rec)::tail)Ma Low(Yb8 pre a Eq Caller)
(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))
Epi Base Room(Yzy pre a dir(w2n tx)Eq(Y21 _ _ _ _ _ Cover)) (proj1 Ga)_).
exists key,owns;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.

Theorem active_root_data(s t:S)rv:
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv Data M Live Sites root_return_frame(terminal_from_heads s M Low Base Heads Key)Run Cut).
Qed.
End Driver.

End ClearArea.
End Qc9P.

Module QdLS.
Import Qht.
Import QgD Qa1o.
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
Import QbT QY QaE Qcy Qdp QahZ QkL Qlr Qlv QcY QN Qaq Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaZd.
Import QaWp.
Import QbC QaA.
Import QaLx Qmk Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbZW Qcdl Qakp Qmk.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwV QwJ QwE QwG Qu5 QdZ.
Import QbAU QZs QlT QdJ Qar QY8 Qgp QbAT QcmV Qadz Qady QmO.
Import Qa54 Qum QZC Qnw QaXe.
Import Qb5N QcM7 Qc9P Qai3 QfR.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygo start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~Yy1 s ->~YzB s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(Yy1 s \/YzB s ->Data s) ->
Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(Yy1 s \/YzB s))as[Early|Later].
{ refine(Ygad bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map(Before Early)_ Run).
intros A B;exfalso;tauto. }
assert(A:~Yy1 s)by tauto.
assert(B:~YzB s)by tauto.
assert(BKey:w2n bs<=w2n(YE bs)).
{ pose proof(proj1(proj1 Live))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
pose proof(YlI bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))
as(wide & Incl & Base & W & Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_ & _ & (_ & WordAt) & _) & _).
destruct(Init A B)as(_ & _ & _ & _ & _ & Dest & _).
destruct Dest as[(key & _ & _ & Field)|(_ & key & w & Field & _)];
exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads
Key Run Cut)as(Undo & (Tables & Reg) & Install).
exact(conj Undo(conj(conj(Yd8 t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.

End ClearArea.
End QdLS.

Module QcmW.
Import QaYb.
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
Import QdH QaQ.
Import QU5 QcR.
Import QbF Qci QhL QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcU Qic QaR Qbo QeG Qbm9 Qbna QaE Qcl QaM QdH QjN Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbK Qap QhJ QaQ QAf Qbg Qbl Qab QjD Qaq.

Import QZd Qcx QHV QbZX QaKQ QaPB Qno Qbsu Q7G Qa3u QY8 Qakp QaD QZ.

Import HostMemory.
Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Lemma unique_prepared_driver(sys s t:S):
code sys=Yi ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed & Inv & _).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YFD)prepared=true)
by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in *;set(outside:=outside_driver)in *;set(root:=prepared)in *;set(p:=driver)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YFD)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YaBa mark outside Closed root sys p s
(YUO mark outside Closed root sys p s C Safe A Live)Hit C p t
(YUO mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.

Import QcH QbEc.
Section Origin.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prepared post ->lower<=clock last ->YD post frame ->
wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
w2n log+YH<=w2n tx ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->
exists launch en mid rv,reached prepared post Ycq launch /\
lower<=clock launch /\Yl en=Yl launch /\
reached prepared post(Yh guestFn_frame_start)en /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
lower<=clock mid /\Yl head=Yl mid /\Ya9X en frame /\
live en /\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L(Fee & Fields & Words & Back & Band)At.
destruct(YcH _ _ _ U P)as(Up & Sp).
pose proof(YbjE input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)D)as Step.
rewrite <-Init in Step.
destruct(Step Up Sp Root Cut Active(proj1 L)Packet Room Run)
as(launch & en & mid & rv & actual & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
assert(Code:code start=Yi)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual(YN _ _ Code _ _ Root)At(Yn _ _ _ _ _ _ Visit Head))as ->.
pose proof(Yn _ _ _ _ _ _ Visit Entry)as To.
pose proof(YaN _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _(conj In _))).
{ pose proof(Y4b _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj(N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg & Cold & Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL & PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(YKM _ _ _ launch en In _).
exact(Q99.fee_rows_growth post launch bs tx log msg fence first wide h h(proj1 Reg)Fence HF Below
ltac:(now rewrite(proj1 Cells))Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v & q & _ & Place & L0 & _).
pose proof(proj1 Reg)as(g & _ & _ & _ & Hp & _ & _ & B & F & M & J & End & _).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold Yo in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as <-.
exact(YbKL post launch bs h h v q HF ltac:(lia)ltac:(now rewrite(proj1 Cells))L0 Place w item
(Yqb en launch w item Live(f_equal Yx(eq_sym In))
(f_equal memaddrs(eq_sym In))(f_equal be(eq_sym In)))). }
intros a W;rewrite <-(Band a W);destruct W as(_ & _ & b & len & O & C);exact(Older b len a O C). }
intros i Fit;rewrite <-(Words i Fit).
pose proof(proj1 Reg)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & Fm & Mf & _).
unfold Yj;apply(Older _ _ _ Fence);unfold YA.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.

End ClearArea.
End QcmW.

Module QcN9.
 
Import QKV QsF.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.

Import QwC.

Import QaA Qas Qaz.

Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.

Import alignment.
Import QhL.
Import QaWp QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.

Import QaD.
Import Qakp QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Q99 Qajj.
Import QVP Qayb.

Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QcmW QbZX QaKQ QHV.
Import QtM.
Section Words.
Context {Yj6:MessageWords}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Yair input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(YgL,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ykg _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YqA)=true.
Proof. vm_compute;reflexivity. Qed.


Import QdZ Qan.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->Yb3 start cut ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
QhK.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycq x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Ya9X en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->
Live head /\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YH<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycq x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YD x child)by(unfold YD in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(Y8F en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YqA)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(YcH _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(YaHZ Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaN _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YD u child).
{ unfold YD;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QhK.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(QbEh.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YY7(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YanI input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(YgJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yami Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0(Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcG x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:QtM.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.

End ClearArea.
End QcN9.

Module QcOa.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Import Ast HostMemory.
Import SourceSemantics.
Import Qavm Qje QHW Qeo Qe6 Qfg Qfm Qai QbA QJ QaQ QG Qaa Qcy Qdp QaR QOH QlT QIR QgD Qaq.
Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbLe Qb5N QaXf QbEb Qec QQ Qaf Qcx QaPB Qakp QbZW Qgp Qnw QMY Qno QaE Qcj Qbh Qaz QIR QcC Qht Qae.


Import QcxT Qft Qady Qadz QHV QIZ Qjn QdH QaWp.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaKQ.
Import QbZX QcN9 QcmW QbC Qas QhK Qan QdZ QVP.
Import Qb5r Qagy QbgW Qfc Q7G Qap QU QN.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~Yy1 head ->~YzB head ->
Yx0 head dir(w2n tx) /\YI5 head dir).

Theorem creation_launch_with_layout input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
opened_child_layout after frame ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
Yj after frame 112=Word msg ->YZ after bs tx msg fence first wide ->
creation_launch_layout ->
creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia)Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & _).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=Yj after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i(proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal ClearZone W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin
(fun q R=>Names _ q(Yn _ _ _ _ _ _ To R))Rp PX Tx In At Ev T H Geometry Initial Fields
(conj Fee(conj St K)))as(_ & F & S0 & WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit & Cache).
refine(conj Limit(conj Cache _)).
destruct(YcH _ _ _ U P)as(Up & Sp1).
pose proof(YfJZ input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite <-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(YdQc input ctxt s0 k lower after frame msg D)as Links.
rewrite <-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _(Y80 after bs tx msg fence first wide Tables)).
- pose proof(Y4b _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp & _ & _ & _ & _ & _ & High & _ & _ & _ & Mf & End & _).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.

End ClearArea.
End QcOa.

Module Qc9Q.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Import Ast HostMemory.
Import SourceSemantics.
Import Qavm Qje QHW Qeo Qe6 Qfg Qfm Qai QbA QJ QaQ QG Qaa Qcy Qdp QaR QOH QlT QIR QgD Qaq.
Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbLe Qb5N QaXf QbEb Qec QQ Qaf Qcx QaPB Qakp QbZW Qgp Qnw QMY Qno QaE Qcj Qbh Qaz QIR QcC Qht Qae.


Import QcxT Qft Qady Qadz QHV QIZ Qjn QdH QaWp.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaKQ.
Import QbZX QcN9 QcmW QbC Qas QhK Qan QdZ QVP.
Import Qb5r Qagy QbgW Qfc Q7G Qap QU QN.
Import QcOa Qcmk QbAO Qgp QaYb QcH Qbt Qbo Qad Qaa Qa4 Qaq QaD Qar.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps(piece:word 64->N->Prop):=

forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~Yy1 head ->~YzB head ->
(forall b len,piece b len ->forall a,YA b len a ->memory head a=memory post a) /\
(forall ws0 item,YaA head ws0 item ->forall b len,piece b len ->
forall c k,YV item c k ->YS b len c k)).


Theorem creation_layout_from_steps parts records zones index:
mapped route ->reached Qbt.YdI route Yax after ->
Yo route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
YpX route dir(w2n tx)parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+YH<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->
(forall b len,piece b len ->forall a,YA b len a ->memory after a=memory route a) ->
creation_directory_steps piece ->
creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep & Away).
refine(YfJz route head driver bs tx log msg fence first packet stop wide dir parts records zones index
M(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Hit Visit))H Before Room Frozen Span Sub Packet
(proj1(proj1 Live))_ Away).
destruct Ready as(_ & _ & _ & _ & Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo & Hi);unfold YA in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.

End ClearArea.
End Qc9Q.

Module QdLT.
 
Import QKV QsF.
Import QyY QKA.
Import QbHZ QDL.
Import QCM QbP8 QfT Qdp.

Import QwC.

Import QaA Qas Qaz.

Import QbgZ.
Import QbUG Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QbEi Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QaOj Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QaPB.
Import Qakp.
Import QbEh QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa3u Qbsu QY8 Qno.
Import HostMemory.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QbLp Qaq Qap.

Import alignment.
Import QhL.
Import QaWp QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.

Import QaD.
Import Qakp QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Q99 Qajj.
Import QVP Qaf9 QaGF.

Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QcmW QbZX QaKQ QHV.
Import QtM.
Section Reads.
Context {reads:ReadPieces}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Yair input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(YgL,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ykg _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl)) (All(strlit "ws")ltac:(cbn;tauto))ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as <-;apply Mem;lia)Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YqA)=true.
Proof. vm_compute;reflexivity. Qed.


Import QdZ Qan.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->Yb3 start cut ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
QhK.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycq x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Ya9X en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->
Live head /\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YH<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start Ycq x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YD x child)by(unfold YD in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(Y8F en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YqA)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(YcH _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(YaHZ Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl)) (Keys(strlit "ws")ltac:(cbn;tauto))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaN _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YD u child).
{ unfold YD;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QhK.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(QbEh.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YY7(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YanI input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(YgJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yami Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0(Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcG x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:QtM.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0
ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1 & it & ow & by0 & _ & _ & _ & _ & Wk1 & _ & (h1 & _ & _ & _ & _ & Nm1 & _) & _);
pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as <-;exact Wk1)Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count World0))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log) (set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.

End Reads.

End ClearArea.
End QdLT.

Module QdLU.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Import Ast HostMemory.
Import SourceSemantics.
Import Qavm Qje QHW Qeo Qe6 Qfg Qfm Qai QbA QJ QaQ QG Qaa Qcy Qdp QaR QOH QlT QIR QgD Qaq.
Open Scope N_scope.
Import QY8.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbLe Qb5N QaXf QbEb Qec QQ Qaf Qcx QaPB Qakp QbZW Qgp Qnw QMY Qno QaE Qcj Qbh Qaz QIR QcC Qht Qae.


Import QcxT Qft Qady Qadz QHV QIZ Qjn QdH QaWp.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaKQ.
Import QbZX QcN9 QcmW QbC Qas QhK Qan QdZ QVP.
Import Qb5r Qagy QbgW Qfc Q7G Qap QU QN.
Import QcOa Qcmk QbAO Qgp QaYb QcH Qbt Qbo Qad Qaa Qa4 Qaq QaD Qar.
Import Qc9Q Qaf9 QdLT.
Import QbEc Qc8H QcNa Qn2.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k(piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
(forall b len,piece b len ->wide b len) ->
(forall b len,piece b len ->w2n log+YH<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->YhE after b len) ->
creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.

pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia)Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & Same & Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof(proj1(proj2 Initial))as(world & item & _ & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & W & _).
destruct(Ydlo en world bs item Cache Place)as(Low & High).
set(zone:=fun(b:word 64)(len:N)=>b=world /\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces(fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a)world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len[I|[-> ->]].
- destruct(Span b len I)as(Lo & Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & BT & _).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(YfyX en bs tx msg fence first wide world item(proj1(proj1 Initial))Prefix Cache Place)as Large.
pose proof(@creation_started_reads ClearZone R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room(fun b len I=>or_introl(Cover b len I))Origin
(fun q R0=>Names _ q(Yn _ _ _ _ _ _ To R0))Rp PX Tx In At Ev T H Geometry
(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial))
(Yhjp en msg tx fence frame wide ext(fun b len I=>or_introl I)Fields)
(conj Fee(conj St K)))as(_ & _ & _ & _ & Final & Key & _).
split.
- intros b len I a A;destruct Ready as(_ & _ & _ & _ & Kept).
destruct(Span b len I)as(Lo & Hi);unfold YA in A.
assert(Band:Y5c tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a(or_introl I)A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world(w2n bs-w2n world)a(or_intror(conj eq_refl eq_refl)));unfold YA;lia. }
destruct(YfyK en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item(Same world item Cache)).
Qed.
End Replay.

End ClearArea.
End QdLU.

Module QcOb.
Import panLang.
Import QaXf.
Import Qu5.
Import QcmV Qc9F QbAU Qadz Qady.
Import Qc9I.
Import Qby.
Import Qc9H QiK Qht Qck QaD.
Import Qao Qns QbEj QbH0 Q7n QaV QJ Qag Qft.
Import Qa7x Qa29.
Import QauU QgD.
Import QTE.
Import Q1o.
Import QMY QIR Qh5 QaG.
Import QdLr QbUH QuV QMA QAE QdH QaQ QcC Qakp QaE Qas.
Import QaXg.
Import QpP.
Import Qih.
Import QdLH.
Import Qc9M.
Import QdZ Qan Qaz.
Import QyY QDL QcxR QaOj.
Import Qrk.
Import QOS.
Import Qbsu.
Import QPE QaPB.
Import QdI.
Import Qec.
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


Import HostMemory.
Import Qagy Qa3u Qno QY8 QcmQ Qah Qmd Qax Qb7.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynx Ycl=true.
Proof. vm_compute;reflexivity. Qed.

Import QY8.

Section ClearArea.
Context {ClearZone:clear_area}.

Theorem process_cache_from_tail(Post:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
YmE en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached Ycl en Yax after ->table_heap_frame en after hp hp ->
(forall key,List.In key Y1A ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
YmE after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Post last) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered
Origin Root Run Cut Name MsgEnd Span(Group & Catalog)Seed Live Tail PostFrame.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(YcH _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdNz input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(site & ls & ret & R & E & V & T & Local & Heap & To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(YN _ _(proj1 M)_ _ Root)open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)
as(Cold & Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link
(Handles(Y80 en bs tx msg fence first owns Group))MsgEnd Span After Cold Current).
Qed.

Import QVg QeW QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaWp.
Import Q5v QaFV QafG.
Import QagA.
Import Qbsl.
Import Qb5N.
Import QbUs QSY QMq.
Import QdLI QcmU QdLJ QcxS QbK Qau QdLL QaC8 QRz QOH QMJ Qof QHW Qiv QK9 Qsh Qbt QyV QaBj QajC QaZ QBS QgD QdI.
Import QbUu Qc5 QcQ QdLM QCk QcC Qh5 QbfX QaQ.
Import QbLa QdLQ QaPB QAv.

Import QaFI QA9 QaM QjN Qdy QfR.
Import QaKQ QbUw QbuY.
Import QbZX QcOa QbZW QlT.
Import QbAO Qgp QbP4 Qcc8.
Import Qb5t QaYb.
Import Qc9Q.
Import Qlq Qmr QdLU QbEc Qn2.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
End Children.

Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame(ready:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->Ya9 start pl ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbH bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->
Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet /\
((Yy1 head \/YzB head ->
Qai3.YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qai3.YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower Yax after msg packet D AfterOrigin)
as(output & InitOut & FromOut).
pose proof(Yn _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcz.finish_body en ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower YpY).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx & Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(YV2 input ctxt s0 k lower Qcz.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcz.finish_body en ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx & Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_heap input ctxt s0 k lower Qcz.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcz.finish_body en ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YaIS start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx & Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(Yct5 input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ DriverAt Hit))M Seeds
(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead))DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_ & LBound & _);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo)
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish
(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia)
HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
refine(QdLS.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
Qed.

Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->Ya9 start pl ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbH bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->
Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame(fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import QZ QcU.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop)frame(x h t:S)hp:
YbH bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
Yau x ->Yo9 x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k Qcxc.Yb83 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qai3.YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live(_ & _ & _ & key & Field & Query)Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(YgJ h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables & Reg).
split.
- refine(QaGj.Yczh _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(QaGj.Yax2 _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq(conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(Yd8 t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fit & EndHeap & _).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
unfold Yj;rewrite(table_older_words _ _ _ _ Heap)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal(@memory _ _)Eq:memory h=memory x).
Qed.

Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)site ->
YJg site ->
QbLf.Ydfz start lower bo arr pl rows n bs ws site ls ret val ->
wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache AreaStart.
assert(FeeStart:Yep tx log s).
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & _).
destruct(FeeSite bs tx log Bs Ts(proj1(proj1 Journal))ltac:(lia)ltac:(lia))as(Ln & OwnJ).
exact(conj(Yb8 site s eq_refl Ln)(YA1 site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process & Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Layout as(_ & _ & _ & _ & _ & Sk0 & Log0 & _).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ pose proof Inv as(_ & All).
destruct(All ws eq_refl)as(_ & idxJ & _).
destruct idxJ as(idx & heap0 & sk & j & owner & tab & _ & SK & J & Cap & _ & After & _).
change(FLOOKUP(globals site)sk_key=Some(ValWord(YE bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as <-;rewrite Log0 in J;injection J as <-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0 & LB0 & BA0 & AX0 & _).
destruct(Create Zero)as(Limit & Order & Roots & Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & TxFit & Fence & _).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & EntryCatalog).
assert(RouteLimit:YdE route dir(YcO(YhE s)tx)).
{ refine(YfKX s route bs pl rows n bo arr tx log buf ws dir floor(w2n fence)packet stop(YhE s)
(path_mapped _ _ _ _ M At)EntryCatalog Limit ltac:(lia)Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(YfK0 site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(YhE s)
Seed Warm(proj2 Journal)Tables SiteFrame Span(fun k I=>Keys k(or_intror(or_intror I)))RouteLimit)
as(parts & records & zones & index & Frozen & PieceBounds & Protected & Big & Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->YhE route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world & item & _ & Place & L0 & _).
refine(YbKL s route bs packet stop world item Prefix ltac:(lia)_ L0 Place w q Z).
apply GKeep;unfold YqZ;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in *.
set(base:=Yag extended packet stop)in *.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)
route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached YdI route create_branch route).
{ rewrite(proj2 Ytt);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Ybp3 route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack(FeeCreation & J0 & DeployKeep)Ln Bag.
pose proof(Yn _ _ _ _ _ _ Outer To)as Path.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet).
{ destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))). }
assert(Nm:Ybt en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(YlK Ybe s _ en log(proj1 Ms)
ltac:(split;vm_compute;reflexivity) (Yn _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL & LB & BA & AX & AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base
M(Yad _ _ _ D)U P Root(proj2 Journal) (or_intror(conj eq_refl eq_refl))Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(YbQ _ en _ st(strlit "process_message")_ Ycl ls0 rt0 Rst
ltac:(split;reflexivity)Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower Ycl call msg packet).
{ destruct Src as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->base b len).
{ intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall & LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BL ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 TablesCall)
(or_intror(conj eq_refl eq_refl))Span Before)as(BagCall & CC & PC & PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet /\
Qai3.YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(Q & R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(Qc9P.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(proj2 Journal)x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(Yn _ _ _ _ _ _ Root VisitCall)Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide & Inc & Group & Env & Empty0 & Zero0 & Placement & Transfer & MsgKeep & ReadKeep).
assert(WrapperKeep:forall a,Qaq.YA msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a(or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qaq.YA in W;lia. }
assert(BK:w2n bs+80<=w2n(YE bs)).
{ apply YlI;destruct(proj1 Reg)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:YuK tx log fence after).
{ refine(Q99.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall)_ HF ltac:(lia)_ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold Y1A;cbn;tauto. }
assert(Protect:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached Yax after p a ->Ybt a log).
{ intros p a Hit;refine(YlK QcQ.creation_body en p a log(YN _ _(proj1 M)_ _ Root)
ltac:(split;reflexivity) (Yn _ _ _ _ _ _ VisitCall(Yn _ _ _ _ _ _ Visit0 Hit))Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->YhE after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world & item & _ & Place & L0 & _).
pose proof(proj1 TablesCall)as(g & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold Yo in Ptr,P0;rewrite P0 in Ptr;injection Ptr as <-.
refine(YbKL call after bs hp hp world item HF ltac:(lia)_ L0 Place w q Z).
exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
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
destruct(PieceBounds b len W)as(Lo & Hi);unfold Qaq.YA in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia)ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia)Names0 Order WrapperKeep Placement Transfer Launch)
as(Drive & Inactive).
assert(Bundle:Yo9 after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world & kb & X & Old);exists world,kb,X.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YaaZ call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X
Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post
input ctxt s0 k after last0 fr D eq_refl U P Seeds(proj2 Journal)Orig0(Names0 _)At0 Layout0 Link
(path_mapped _ _ _ _ M At0)Named0(proj1(proj2 Layout0))Run0 Cut0(Inc _ _(or_intror(conj eq_refl eq_refl)))
Before0(conj(conj Group(proj2 Reg0))(conj Cold1 Current))Transfer Size NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
Protect Env Empty0 Zero0 Placement(YsY call after bs tx msg fence first base hp hp(proj1 TablesCall)HF LinksCall)
Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
(creation_prepared after msg tx log fence fr wide)D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)Names0 Orig0 At0 Before0 Protect Drive
post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit & Result).
assert(Early:Yy1 head \/YzB head ->
Qai3.YEa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)
as((Caller & JournalH) & Untouched & SameTarget).
pose proof(Names0 _ head(Yn _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
assert(SB:sourceBase<=w2n YF)by(vm_compute;discriminate).
split.
- exact(conj Caller(Yd3H head bs pl rows n bo arr tx log buf msg fence first ltac:(lia)
(YlI bs ltac:(lia))ltac:(lia)NamesH Untouched JournalH(proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_ & _ & _ & dst & WordAt & Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre & (Rt & Ct) & Key).
exact(conj Exit(conj Pre(conj(conj(Yd8 finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr
x h t top(proj2 Journal)Inc(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output & Out0 & Sub).
assert(J:Ybt call log).
{ refine(YlK QcQ.creation_body en _ call log(YN _ _(proj1 M)_ _ Root)_ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_ ltac:(lia) (proj2 Journal)J
(ex_intro _ output(conj Out0(Yn _ _ _ _ _ _ Sub Hit)))
(Yn _ _ _ _ _ _ Root Hit)Room).
intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet
M(Yad _ _ _ D) (YeD input ctxt s0 k _ _ en _ D Root(or_introl eq_refl))
U P Root Ex ltac:(lia)Name
Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames & Geometry).
destruct Layout as(_ & _ & Target & _ & Geo & _);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(Path:reached YdI route(Yh guestFn_account_deployable)en)
by exact(Yn _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & Mf & _).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len /\Qaq.YA b len a).
{ intros a[W|(_ & Hi & b & len & R & W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qaq.YA in *;lia].
- destruct R as[R|[-> _]];[now exists b,len|unfold Qaq.YA in W;lia]. }
split.
1:{ pose proof(Yamz site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call)as Operand.
destruct Geometry as(BL & LB & BA & AX & _).
refine(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_(Yn _ _ _ _ _ _ Visit Path)Room _
KeyStart KeyLog ltac:(lia) (proj1 Operand)Reg Ex ltac:(lia)_).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- intros p l[R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world & item & _ & _ & _ & _ & G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(YKM _ _ _ route en eq_refl _).
refine(Q99.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
+ left;right;auto.
+ apply GKeep;unfold YqZ;cbn;tauto.
+ exact(YKM _ _ _ s site eq_refl(conj FeeStart(YbIm s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended
(creation_watch msg log packet base)D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros a[[L H]|[L[H _]]];lia)
(fun b len R=>or_introl(or_introl(or_introl R)))Saved en mid v packet stop
_ _ _ _ Null _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span ltac:(intros a[[L H]|[L[H _]]];lia)Reg).
- exact(Yamz site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- exact(YaUn site route ls tx msg bs fence first packet stop extended Storage Cold Tables
ltac:(left;left;left;left;left;right;right;right;right;right;auto)Prefix Room).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J & Cap);unfold Ybt;rewrite !GKeep by(unfold YqZ;cbn;tauto);exact(conj J Cap).
- exact(YaUr site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Null).
- exact(YaAv site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(YaPv route en _ _ _ _ _ eq_refl(YaPu site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))
_ _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span Reg _ _ Prior).
- exact(Yamz site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J & Cap);unfold Ybt;rewrite !GKeep by(unfold YqZ;cbn;tauto);exact(conj J Cap).
- exact(YaAv site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- exact(Yb8 route en eq_refl(YaQb s route bs tx msg fence first packet stop extended Tables Prefix(proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
destruct(Ybpm s bs pl rows n bo arr tx log buf msg fence first extended Tables
(fun b len R=>or_introl(or_introl(or_introl R)))LowBs KeyStart ltac:(destruct Geometry as(_ & LB & BA & AX & _);lia)
Jnames Storage(proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world & kb & X & Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL & LB & BA & AX & _).
exact(YaaZ s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail(fun x=>process_cache_exit start x bs arr tx msg fence first packet)input ctxt s0 k lower bo arr pl rows n bs ws D U P
en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior(Yc1P _ _ _ _ _ _ _ _ _ Live)
after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0(Yc1P _ _ _ _ _ _ _ _ _ Current))as Sites.


assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow & PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(YbRQ s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cold Storage SendCell Al(or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)
PtrLow PtrEnd _ Heap(proj1 Init)HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yae false] ->
FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(YbmT site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more
Seed Warm SiteFrame HF(fun name I=>Keys name(or_intror(or_intror I)))Names(proj1 Reg)
(or_intror(conj eq_refl eq_refl)))as(Scan0 & _).
pose proof Layout as(_ & _ & Ptr24 & _ & Geom & SkSite & LogSite & _).
assert(BSKey:w2n bs+80<=w2n(YE bs)).
{ apply YlI;destruct(proj1 Init)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
assert(Recipient:Ysb site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(YagR site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold Yo in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as <-.
pose proof(YagR en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(Ybmv site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yafe site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yafe en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h & _ & _ & _ & PtrH & _ & Max & _).
unfold Yo in PtrH;rewrite HpStop in PtrH;injection PtrH as <-;exact Max. }
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin
ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia)Scan0 Current
(proj2 Journal)Before(fun p z R=>JournalAt p z(Yn _ _ _ _ _ _ Visit R)) (YbBn s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_ & LB & BA & AT & _);lia)Joint)as(Loop & ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia)Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound
AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields))Dispatch)as Depth.
 
pose proof(Qa53.dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin
ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia)Scan0(Yc1P _ _ _ _ _ _ _ _ _ Current)
(proj2 Journal)Before(fun p z R=>JournalAt p z(Yn _ _ _ _ _ _ Visit R)) (YbBn s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint0.
destruct(Qa53.split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_ & LB & BA & AT & _);lia)Joint0)as(Loop0 & _).
pose proof(QaIa.dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia)Loop0)as Dispatch0.
pose proof(QaEm.initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound
AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0(Yc1P _ _ _ _ _ _ _ _ _ Current))Fields))Dispatch0)as Depth0.
assert(InitialStorage:YoW after tx fence).
{ refine(Ycdi s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0 & _ & _ & _ & Ph & _ & _ & _ & _ & Fm & Mf & End0 & _).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:Yep tx log after).
{ destruct Owned as(world & item & _ & _ & _ & _ & G).
pose proof(YaG9 site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count
(conj(Yb8 s site eq_refl(proj1 FeeStart))(YA1 s site tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(YaG9 en after bs tx log msg fence first stop stop more(proj1 Init)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y1A;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth0)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))ltac:(lia)ReplayLoop)as Replay.
assert(Plain:forall x,Qakp.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start x ->
QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start x)
by(intros x(A & B & C);exact(conj A(conj B(Yc1P _ _ _ _ _ _ _ _ _ C)))).
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame
D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ Visit Hit))AfterOrigin AtAfter Before _
(fun post AtP RunP ActP LP RdP head finish out VH DB DC LH=>Drive post AtP RunP ActP(Plain _ LP)RdP head finish out VH DB DC(Plain _ LH))).
intros b len[Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_ & LogEnd & BoEnd & ArrEnd & _).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more
ltac:(lia)after depth finish handler v(proj1 Reg)FeeAfter InitialStorage Hit Same Md Active Rec Cells Data
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))DepthBody DepthCut DepthFr
(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame
D eq_refl AtAfter AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right])
(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx U P ltac:(lia)FloorBound
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)
Layout0(proj1(proj2 Layout0))Md Hit Same BSKey KeyLog ltac:(lia)
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Order Depth Replay Nonempty))as((Links & Owner) & StH).
pose proof(YbhV handler bs arr tx log Owner)as Clear.
assert(ActiveH:Yak handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd4 handler bs tx msg fence first more _
(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(YbAF handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ActiveH ltac:(lia)ltac:(lia) (JournalAt _ _(Yn _ _ _ _ _ _ Visit To))StH Owner)as(address & LiveH).
destruct Saved as(bank & Bank & _).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet
(path_mapped _ _ _ _(path_mapped _ _ _ _ M AtAfter)To) (proj1 Layout0)EvH MsgH Bank Links(proj2 Journal)
LiveH Clear Eval(proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds(proj2 Journal)AfterOrigin(fun z R=>JournalAt _ z(Yn _ _ _ _ _ _ Visit R))AtAfter Layout0 Link
(path_mapped _ _ _ _ M AtAfter)Named(proj1(proj2 Layout0))Exec T
(or_intror(conj eq_refl eq_refl))Before(conj Reg(conj Cold0 Current))Fields(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Scan0 _(system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Children).
intros b len[I|I];[left;left;now left|now right].
Qed.

End ClearArea.
End QcOb.

Module Qa8R.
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
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QUf Qh5 Qah Qba QgF QeH QGI QaR.

Import alignment.

Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Import QY8 QcmQ QcOb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ClearArea.
Context {ClearZone:clear_area}.

 
Theorem Yhr3 input ctxt s0 k lower bo arr pl rows n bs ws en site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
w2n YF<=w2n bs ->YMO start site(lower+1)bs ->
Y4o site ->YavA start en site bo arr pl rows n bs ws ->
Yhr1 start lower bo arr pl rows n bs ws site ls ret val ->
reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
let entry:=set_locals ls(dec_clock site)in evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->YdZ start site bs arr ->
(forall tx,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->YbCg tx site) ->
exists tx msg fence first packet,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\Ya entry(strlit "msg")msg /\val=ValWord packet /\
process_cache_exit start ret bs arr tx msg fence first packet.
Proof.
intros D start U P KeyLo Arr Front Packet Reserve(Inv & Env & _)Children At Enter entry Run Cut Cache Ready.
destruct Env as
((tx & log & buf & dir & floor & fence & e & ToE & ToSite & Fence & J & B & Buf & Floor & Group & Scan & Seed & Install &
msg & first & Named & Warm & Regular & SenderRegion & Empty & ptr & Target & Dest & Safe) & Position).
set(base:=YOL(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg first Warm)as(Tables & Cold & Storage0).
pose proof(Yakf site bs tx msg fence first _ _ bo arr KeyLo Arr Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields:YagS site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first)
by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Ygbo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
msg ptr tx log buf dir floor fence first D U P At Enter Run Cut Inv Fields)as Layout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Reserve as(bs0 & tx0 & msg0 & f0 & ft0 & key & Bs0 & Ts0 & Msg0 & Sender & SendCell & Reg).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Ts in Ts0;injection Ts0 as <-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as <-.
set(owns:=Yazo base key).
assert(Full:YaR site bs tx msg fence first owns)
by exact(YaTk site bs tx msg fence first f0 ft0 base key Tables Reg).
pose proof(Yaun entry bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first
(Yakr _ _ _ _ _ _ _ site entry(path_mapped _ _ _ _ M At)eq_refl Inv)Layout)as Journal.
destruct Packet as(env & pl0 & rs0 & n0 & bo0 & arr0 & tx0 & log0 & buf0 & Route & T0 & J0 & Earlier).
rewrite Ts in T0;injection T0 as <-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as <-.
pose proof(YaiA start site env(lower+1)bs pl rows n bo arr tx log buf msg fence first owns
pl0 rs0 n0 bo0 arr0 buf0 M Route Front Full(fun b len R=>or_introl(or_introl R))Warm Earlier)as Owned.
destruct(Children key msg ptr tx log buf dir floor fence first Sender SendCell(proj1 Reg)At Enter Run Cut Layout
Journal Full Cold Storage0 Position Seed Warm SenderRegion Empty Dest Safe Owned Cache(Ready tx Ts))as(packet & -> & Exit).
exists tx,msg,fence,first,packet;exact(conj Ts(conj(proj1 Layout)(conj eq_refl Exit))).
Qed.
End ClearArea.
End Qa8R.

Module Qa3v.
 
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

Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Local Abbreviation account := (Yh guestFn_get_account).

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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj QhX QQ Qaq Qar Qad Qa4.
Import Qgp Qsw Qem Qb7 QjX QdD Qc1 QJ Qaf QG Qab Qai Qaa Qah QhW QbX Qas QZ Qac QN QT Qae.
Import Qva.
Import QmA Qxe.
Open Scope N_scope.


Import QaTm Qva Qlq Q3r Q5P QHU QrB QBv Qm8 QD2 QlH QjG QPk QgA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd4.
Import QAn.
Import QbT.
Import QbnM Qge QaD.
 
Class ReadZone:Type:=read_zone:word 64->N->Prop.
Section Zone.
Context {zone:ReadZone}.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
YnB s bs pl rows n bo arr tx log buf cell directory floor zone.

Lemma Yd6H {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Qem.withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(YhpU s bs pl rows n bo arr tx log buf cell directory floor zone). Qed.

Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(YVm s t bs pl rows n bo arr tx log buf cell directory floor zone). Qed.

 
Lemma Yfk8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top(lo:N):
mapped s ->YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Qem.withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
lo<=floor ->(lo<=w2n bs \/lo<=w2n arr+128) ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Group(h & ps & rs & zs & Dir & Snap & Ix & Floor & Bound & Regions & Reads)Scan H T Grow Dom Byte LoF LoA Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as ->.
assert(Pieces:forall b len,Yea s hp directory ps rs zs b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[Lo Hi].
pose proof(Yun s hp directory ps rs zs floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(YmL s hp directory ps rs zs Dir b len Piece);apply Keep;lia. }
pose proof(YoN s t hp top directory ps ps rs zs Dir M Dom Byte T
Grow(or_introl eq_refl) (Names _(or_introl eq_refl))Pieces)as DirT.
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs H Block Tx Full)as(index & Global & _ & Low & Ready & Apart & _).
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor zone Scan).
exists top,ps,rs,zs;split;[exact DirT|].
apply(Yaqr s t hp top directory ps ps rs zs zone index Dir Reads Pieces Global
(Names _(or_intror(or_introl eq_refl)))Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Content Grow Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yc1 s hp index b len(conj Base(conj Width(conj Wide Content)))Seg)as(Sl & Sh).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;split;reflexivity|exact Seg]).
unfold YS in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix;unfold sourceBase in Base.
apply Keep;[|lia];destruct LoA as[LoB|LoB];[destruct Prefix;lia|lia].
Qed.

Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
cbv zeta;intros;eapply Ya1M;eassumption.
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
intros builder M Group C Below H T A Span Dom Byte Keep Names.
refine(Yfk8 en last bs pl rows n bo arr tx log buf cell directory floor hp top(w2n bs)M Group C
(Q3r.scan_catalog_above_block en last bs pl rows n bo arr tx log buf cell directory floor hp top M Group(Yd6H _ _ _ _ _ _ _ _ _ _ _ _ _ C)Below H T A Span Dom Byte Keep Names)
H T(proj1 Span)Dom Byte Below(or_introl(N.le_refl _))Keep _).
intros k I;apply Names;destruct I as[<-|[<-|[]]];cbn;tauto.
Qed.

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
intros builder M Group C Gap Before After FloorHi Gl Dom Byte Keep.
destruct(Q5P.descriptor_gap_scan_layout s t bs pl rows n bo arr tx log buf cell directory floor
M Group(Yd6H _ _ _ _ _ _ _ _ _ _ _ _ _ C)Gap Before After FloorHi Gl Dom Byte Keep)as(G & Scan & Rest).
split;[exact G|split;[|exact Rest]].
pose proof C as(hp & ps & rs & zs & Dir & _).
refine(Yfk8 s t bs pl rows n bo arr tx log buf cell directory floor hp hp(w2n arr)M Group C Scan(proj1 Dir)_(N.le_refl _)Dom Byte
FloorHi(or_intror(N.le_add_r _ _)) (fun a A _=>Keep a(or_intror A)) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)).
unfold Yo;rewrite Gl;exact(proj1 Dir).
Qed.

Theorem YlQJ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
YnB en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnB last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor FloorS C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,Yea en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yea en hp directory parts records zones b len ->
forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(YmL en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
apply(Yaqr en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo & End).
pose proof(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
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
intros D start At Nib NB SB NF SF EF U P L C Run Cut.
destruct(QHU.ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor extra nib rv
D At Nib NB SB NF SF EF U P L(Yd6H _ _ _ _ _ _ _ _ _ _ _ _ _ C)Run Cut)as(Lt & _ & Words).
split;[exact Lt|split;[|exact Words]].
exact(YlQJ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor zone nib rv D At Nib NB U P(proj1 L)SB NF SF C Run Cut).
Qed.

Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
exact(Yd5t s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external zone Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run).
Qed.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
(forall nm,List.In nm[strlit "bs";strlit "ts";Yae false;strlit "bal_accounts"] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M L C H Ht Align Span Before Past Aft Fl D B W Names.
destruct(QbnM.ordinary_journal_frame s t bs pl rows n bo arr tx log hp next buf cell directory floor extra
M L(Yd6H _ _ _ _ _ _ _ _ _ _ _ _ _ C)H Ht Align Span Before Past Aft Fl D B W Names)as(Lt & Scan).
split;[exact Lt|].
refine(Yfk8 s t bs pl rows n bo arr tx log buf cell directory floor hp next(w2n arr+128)M(proj1 L)C Scan H Ht(proj1 Span)D B
Fl(or_intror(N.le_refl _))_ _).
- intros a A Top;apply W;[exact Top|lia].
- intros k[<-|[<-|[]]];apply Names;cbn;tauto.
Qed.

End Zone.
End Qa3v.

Module QdLV.
 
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
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Import Qva QaTm Q6r.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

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
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia.
}
destruct(Yeof st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached QG.entry_call start YsE v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
}
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(Yn _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y4V _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia.
}
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ AtA),<-(Qbg.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.



End Zone.
End QdLV.

Module QdLW.
 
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
Import Qva QaTm Q6s.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation body:=(YdF false).

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation encoder:=(Yh guestFn_encode_transaction).

Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)YbJF=true.
Proof.
vm_compute;reflexivity.
Qed.

Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof.
vm_compute;reflexivity.
Qed.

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
apply(proj2(YdiN m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
}
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YP _ _ _ _ Run Me)|split;[apply Names;cbn[YbJF List.In];tauto|]].
intros hp Hp.
destruct(YdJi start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold Yo in Hp;rewrite Hp in H;injection H as <-.
destruct(YdiN m enc Index)as(Mem & Gl).
assert(Ae:YaL enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold YaL;rewrite !Gl by discriminate;auto.
}
destruct(Yhr2(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem).
}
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
End Zone.
End QdLW.

Module QdLX.
 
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
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Qva QaTm QYv.
Import Qa3v QdLV QdLW.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo /\len=Yc5 bo arr.

Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
(forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,Ycs bs pl rows n bo arr tx log buf extra m ->Ycs bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf(pub & count & txs & rcs & Pub & Count & Fields & Lo & Sz & Hi)
(Out & _)Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st & Tail & St & Ms & BoName & After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_ & Dom & W).
destruct Out as(h & sk & hdr & tab & Heap & _ & _ & Order & (Bo & _ & (endhp & EndHp & Bound & Cap) & _) & _).
unfold Yo in EndHp;rewrite Heap in EndHp;injection EndHp as <-.
destruct(After h Heap)as(Older & Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yj st bo 24=Word txs).
{ unfold Yj;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia].
}
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs & Cs & Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf
(Layout _(receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo)DomS SlotS Bs ltac:(lia)ltac:(lia)GapS Gs Cs)as(Ga & Ca & Keep & Lift).
split;[exact Ga|split;[exact Ca|]].
split;[|intros extra L;exact(Lift _(Layout _ L))].
intros hp a Hp Above End.
unfold Yo in Hp;rewrite Heap in Hp;injection Hp as <-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.

Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words & _);exact(conj G(conj C Words)).
Qed.

Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,Yo m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]].
intros hp a H Lo Hi;exact(Words hp a H(or_intror Lo)Hi).
Qed.

Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
cells c ->
(forall off,List.In off[48;56] ->Yj alloc pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj alloc bo off=Yj m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
destruct Inv as((h & sk & hdr & tab & Hp & _ & _ & Order & (_ & _ & (endhp & EndHp & Bound & Cap) & _) & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
unfold Yo in EndHp;rewrite Hp in EndHp;injection EndHp as <-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;
apply(Keep h _ Hp);rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Zone.
End QdLX.

Module QdLY.
 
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
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import QYv QaEV QdD QcD Qc1.
Import Qva QaTm QcKL.
Import Qa3v QdLX.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
exists storage,Yj alloc tx 32=Word storage /\ Yd5 alloc storage /\
w2n tx+72<=w2n storage /\ forall hp,Yo m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]].
destruct(YMe start pre m M B Site Fresh)as(base & h & Low & Step & Ts & Hp & Al & Size & Tables).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);rewrite T in Ts;injection Ts as <-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(YaCE _ _ _ _ _ row I Tables)as(storage & stop & After & ((_ & Sl) & Room & ks & ns & ord & half & Layout & Head & Root & Rest) & End).
rewrite Step in After.
exists storage;unfold Yd5,Yj.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold Yo in H;rewrite Hp in H;injection H as <-;lia].
Qed.
End Zone.
End QdLY.

Module Qc9R.
 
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
Import QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT.
Import Qva QaTm QQL.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YAt=true /\
globals_check(Yae false)(preserves_key(Yae false)24)YAt=true.
Proof.
vm_compute;split;reflexivity.
Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)YAt=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)YAt=true.
Proof.
vm_compute;split;reflexivity.
Qed.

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
split;[exact End|rewrite W,Mem;reflexivity].
}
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
rewrite G,FLOOKUP_UPDATE;reflexivity.
}
assert(Active:YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yab5 alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead
ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))).
}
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



End Zone.
End Qc9R.

Module Qb5O.
 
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
Import QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag QrB.
Import Qva QaTm Q5Q.
Import Qa3v Qc9R.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:
mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:Yo t h)by(unfold Yo;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A
ltac:(lia)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)ltac:(intros;rewrite Gl;reflexivity))as(Gt & Ct).
split;[|exact Ct].
exact(YYc s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop(N.le_refl _)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.



End Zone.
End Qb5O.

Module QdLZ.
 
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
Import Qadx QEz Qa8.
Import Qva QaTm Q5p.
Import Qa3v Qc9R Qb5O.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation price := (Yfy "price").

Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").

Local Example admission_prefix_checks :
first_before mark price(YdF false)=Some YB1 /\
spine_slot price(strlit "sender")sender_body=true /\
Ylk validation(before_mark price Ya1W)=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.

Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
exists alloc key,caller_path mark YB1 alloc(YdF false)m /\
Yo alloc key /\Ya p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor extra,
let regions:=Ymy extra key in
w2n YF<=w2n bs ->w2n bs<=floor ->
Ycs bs pl rows n bo arr tx log buf extra alloc ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\Ycs bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(Yzh mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YQm price YfP p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yc8S _ _(path_mapped _ _ _ _ M Ra)Edge
(fun hp=>Yc8N start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(YBr _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YaKN _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Ya1W post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)].
}
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run
ltac:(pose proof(YaH _ _ _ _ E);lia)Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(YfW _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YcEW).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf6 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)
as(Q & L & Fit & Old & Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf(Ymy extra key)c dir floor Mp
(eq_trans(eq_sym Data)Kept)ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Post))
L(Sc c dir floor Below Scan))as(Lp & Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.

Theorem ordinary_admission_route input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
exists alloc key,caller_path mark YB1 alloc(YdF false)m /\
Yo alloc key /\Ya p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor,
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
w2n YF<=w2n bs ->w2n bs<=floor ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\Ycs bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Heap & Sender & Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor(YoR bs pl rows n bo arr tx log buf)
SB Below(Ya4V _ _ _ _ _ _ _ _ _ _ Group)Scan).
Qed.
End Zone.
End QdLZ.

Module QdL0.
 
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
Import Q5p QcKL QaEV QcD Qc1.
Import Qva QaTm Q9G.
Import Qa3v QdLY QdLZ.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation price := (Yfy "price").

Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").

Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
exists key storage,let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
Ya p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
Ycs bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
Yj p tx 32=Word storage /\Yd5 p storage /\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M(Yad _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)
as(G & C & storage & Sl & Rt & Order & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit & Q & L & Sc & Words).
destruct G as(h & os & fs & H & Al & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & Uq & Gr & B).
unfold Yo in H;rewrite Hp in H;injection H as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj alloc tx 32=Word(Yv q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yc1 alloc key q(Yv q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _(conj _ Order))))))).
- unfold Yj;rewrite Words;[exact Sl|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
- unfold Yd5,Yj;rewrite Words;[exact Rt|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
Qed.
End Zone.
End QdL0.

Module Qc9S.
 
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
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Qcsg QsU QX5 QcM Qbk Qkb QaU Qrw Qba QqA Qah QbR Qaqn Qym.
Import Qva QaTm QaaN.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation body:=(Yrb).

Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].

Local Example keep_names:YapN YdNi names body=true.
Proof.
vm_compute;reflexivity.
Qed.

Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n bs<=floor ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(Yb1f input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ Cs
(proj2 Qrw.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked Yec st body s Cs eq_refl Full));exact W.
}
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(YbUI start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold YapN in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run).
}
assert(Ht:Yo t h)by(unfold Yo;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yab5 s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))
Dom Byte(fun a L _=>High a L)).
}
split;[exact(YYc s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht(N.le_refl _)Dom Byte(fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)
Dom Byte(fun a L _=>High a L)(fun nm I=>Names nm(or_intror I))).
Qed.
End Zone.
End Qc9S.

Module QdL1.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.
Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ Qaf QU Qcp Qaz QaO Qab.
Import QaJc.
Import Qva QaTm QbPs.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
forall storage,Yj s tx 32=Word storage ->
Yj t tx 32=Word storage /\Yj t storage 56=Yj s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit & Cover)Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(YWF(Yh guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
pose proof(YaKP en fin rv(proj1(path_mapped _ _ _ _ M At))Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal(@globals _ _)Frame)).
rewrite Gf,(Names(strlit "journal")ltac:(cbv[Yv2 List.map List.In];tauto)),
(Names(strlit "journal_cap")ltac:(cbv[Yv2 List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:Yj en tx 32=Word storage).
{ unfold Yj;rewrite Write;[exact Slot32| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
destruct(YcZ6 bs pl rows n bo arr tx log buf extra en fin false row tab key value rv
Le Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))
as(Stable & Root).
change(Yj(Yl t)tx 32=Word storage /\Yj(Yl t)storage 56=Yj s storage 56).
rewrite Frame;split;[exact Stable|];change(Yj fin storage 56=Yj s storage 56);rewrite Root.
pose proof Layout as((h & os & fs & Hp & _ & _ & _ & _ & _ & _ & _ & Trs & _ & Group & _) & _).
unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Trs InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj s tx 32=Word(Yv q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
pose proof(Yc1 s hp q _ _ Ready Seg)as(_ & LimitQ).
assert(Jr:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx log YH).
{ left;unfold Ybp;right;right;right;left;right;auto.
}
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold YS in Away.
unfold Yj;apply Write;rewrite Addr,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End QdL1.

Module QcOc.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.
Import Qva QaTm QD2.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Section OrdinaryMarks.

Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).

Variable extra:word 64->N->Prop.

Local Abbreviation builder := (BuilderKeyBuffer buf).

Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).

Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Ycs := (QD2.Ycs bs pl rows count bo arr tx log buf extra).
Hypothesis CellFit:w2n cell+8<=w2n bs.

Hypothesis BufFit:w2n buf+64<=w2n tx.

Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Lemma ordinary_catalog_set(s t:state 64 F) (block:bool)row tab key value ret:
Ycs s ->scan s ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ycs t /\scan t /\forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(QD2.YdJj bs pl rows count bo arr tx log buf extra s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G & Bounds & Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor
block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit
ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b & len & R & W);
exists b,len;exact(conj(or_intror(or_introl R))W))Bounds Apart Body).
Qed.

Lemma ordinary_record_mark(s t:state 64 F)addr ret :
mapped s ->Ycs s ->scan s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Ycs t /\ scan t /\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Ycs ent)by(change(Ycs(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true YaC(Yv item)addr(n2w 1)v
L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(Ycs(Yl t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.

Lemma ordinary_transaction_mark(s t:state 64 F)addr :
mapped s ->Ycs s ->scan s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Ycs t /\ scan t /\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Ycs ent)by(change(Ycs(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row(Yv item)addr(n2w 1)v
L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(Ycs(Yl t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.

Local Abbreviation opt := (Yh guestFn_get_account_optional).

Local Abbreviation owns_words s t := (forall b len a,extra b len ->YA b len a ->memory t a=memory s a).

Theorem ordinary_optional_account(s t:state 64 F)addr rv :
mapped s ->Ycs s ->scan s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Ycs u ->scan u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Ycs v /\scan v /\owns_words u v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Ycs t /\scan t /\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Ycs u /\scan u /\owns_words s u)
_ _ _ s t addr rv M(conj L(conj C(fun _ _ _ _ _=>eq_refl)))Q Addr _ Run).
- intros u v Frame(Lu & Cu & W);split.
+ change(Ycs(Yl v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(Yl v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here(Lu & Cu & W)Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.

End OrdinaryMarks.
End Zone.
End QcOc.

Module QdL2.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.
Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ Qaf QU Qcp Qaz QaO Qab.
Import Qva QaTm QbPr.
Import Qa3v QcOc.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,extra b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit & Cover)Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(YWF(Yh guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code
en fin false row tab key value rv Le Ce Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body)
as(Lf & Cf & Keep).
split;[change(Ycs bs pl rows n bo arr tx log buf extra(Yl t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_ & _ & Hi);destruct W;lia|exact Away].
Qed.
End Zone.
End QdL2.

Module QdL3.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.
Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ QU Qcp Qaz QaO Qab.
Import QbPr QbPs Qx8 Qbs QaB QdV QaT Qaf Qav.
Import extra.
Import Qva QaTm QbYT.
Import Qa3v QdL1 QdL2.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(YC3 TransactionWrite expr out,s)=(None,t) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
(forall storage,Yj s tx 32=Word storage ->Yj t tx 32=Word storage /\ Yj t storage 56=Yj s storage 56) /\
forall b len a,extra b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=Yv item)in *.
assert(Dst:eval s(YC5 TransactionWrite)=Some(ValWord tab))
by(exact(YAZ s "ts" tx 16 tab Ts Slot)).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Lz & Cz & Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Jz & Capz & Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End Zone.
End QdL3.

Module QdL4.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.
Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ QU Qcp Qaz QaO Qab.
Import QbPr QbPs Qx8 Qbs QaB QdV QaT Qaf Qav.
Import extra.
Import QbYT Q5Q QbOy QT9 QcD Qayi Qag.
Import Q8d QQf Qat QaB QcE Qgh.
Import Qva QaTm QbnN.
Import Qa3v QdL3 Qb5O.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Section SenderCommit.

Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).

Local Abbreviation layout := (Ycs bs pl rows n bo arr tx log buf extra).

Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).

Definition sender_commit_invariant(s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj s tx 32=Word storage /\ Yd5 s storage.

Theorem ordinary_sender_commit(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v /\Yx u=Yx v /\memaddrs u=memaddrs v /\be u=be v /\sender_commit_invariant v /\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u /\kept u).
{ intros u(v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,Yd5,Yj,kept in *;rewrite Mem,Gl;auto 9.
}
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8.
}
assert(Data:YaNo P).
{ intros u v Mem Gl Dom Be(x & Mx & D & B & E & Invx & W);exists x;unfold Yx in *;rewrite Mem,Gl,Dom,Be;auto 8.
}
apply Get;unshelve refine(YciX P key Data _ _ s t val ret M(Build s M Inv ltac:(intros b len a X Y Z;reflexivity))Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(YP _ _ _ _ Write Mu)|unfold sender_commit_invariant,Yd5;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:Y02 u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YQn u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.

Lemma sender_commit_frame(u v:state 64 F):
Yl v=Yl u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame(Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj(Yl v)tx 32=Word storage /\Yd5(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.

Theorem ordinary_sender_commit_tail(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Ywb,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(YaB _ _ s t ret(eq_refl:falls_through(Yyz(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(Y9z s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val
(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(sender_commit_frame s en Entry Inv)A V Body)as(I & W).
pose proof(eq_trans(Yjk _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(Yl t)a=memory(Yl s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.

End SenderCommit.
End Zone.
End QdL4.

Module Qc9T.
 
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
Import Qah QT QiO QhV Qba.
Import Qva QaTm QHU.
Import Qa3v QcOc.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation optional := (Yh guestFn_get_account_optional).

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
End Zone.
End Qc9T.

Module QcmX.
 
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
Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Import Qva QaTm Q7U.
Import Qa3v Qc9T.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation account := (Yh guestFn_get_account).

Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)].
}
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
forall base len a,extra base len ->YA base len a ->memory mid a=memory b a).
{ destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge].
}
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm & Cm).
split;[exact(YYc b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
intros base len a Own[_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia.
}
destruct Transition as(Lm & Cm & Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(Yl t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Zone.
End QcmX.

Module QdL5.
 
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
Import Qah QT QiO QhV Qba.
Import QHU QSd QaFf.
Import Qva QaTm QcE7.
Import Qa3v QcOc.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation optional := (Yh guestFn_get_account_optional).

Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr storage rv:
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
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor(F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra(fun u=>Layout u /\Scan u /\Yhf tx storage u)
_ _ _ s t addr rv Ms(conj L(conj C Empty))Q Addr _ Run))).
- intros u v Frame(Lu & Cu & E);split;[change(Layout(Yl v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(Yhf tx storage(Yl v));rewrite Frame;exact E.
- intros u v a Mu(Lu & Cu & E)Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv(Ygv5 bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu(Lu & Cu & E)Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a r Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv(YgvQ bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here(Lu & Cu & E)Body Time.
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib.
}
pose proof(Yn _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & _).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h & _ & _ & Hp & _ & High & _) & _).
apply(YaeA bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(YjH u v x r(YN _ _(proj1 M)_ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End Zone.
End QdL5.

Module QcOd.
 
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
Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Import Q7U QSd QcE7 QbD.
Import Qva QaTm QaV1.
Import Qa3v Qc9T QdL5.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation account := (Yh guestFn_get_account).

Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)].
}
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz & Cz & _).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
change(Yhf tx storage(Yl t));rewrite Result;change(Yhf tx storage mid).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Ez].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge].
}
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
exact(YaeA bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez(fun a _ H=>Keep a H)).
Qed.
End Zone.
End QcOd.

Module QdL6.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import QaQw Qav4 Q8d Qa8q QsQ Qbo.
Import QSd QaV1 QbeU.
Import Qva QaTm QbrX.
Import Qa3v QcmX QcOd.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yp2 balance)s ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists mid fin,reached(Yp2 balance)s Ywb mid /\
evaluate(Ywb,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ycs bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
(forall b len a,regions b len ->YA b len a ->memory mid a=memory s a) /\
Ya mid(strlit "addr")key /\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Yp2 balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:YbkM b balance).
{ intros Bal x X;apply(Yb7F start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X.
}
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(YcAY _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yaa h(n2w 56))in *.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(YYc b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ intros base len a Inside W.
destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_ & _ & Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+ split.
* unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|].
intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YaeA bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.






End Zone.
End QdL6.

Module Qc9U.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import QaQw Qav4 Q8d Qa8q QsQ Qbo.
Import QSd QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.
Import Qva QaTm QbgH.
Import Qa3v QdL4 QdL6.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price(Yp2 balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n bo /\
forall b len a,regions b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(YuZ input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia)Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit)
as(Ifin & W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]].
intros base len a R InWord Away;change(memory(Yl t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.

Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price(Yp2 balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
forall b len a,regions b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len[[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv & _ & _ & W).
exact(conj Inv W).
Qed.
End Zone.
End Qc9U.

Module Qc9V.
 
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
Import Q9O Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import Qav4 Q8d Qa8q QsQ Qbo.
Import QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.
Import QbgH QabJ QVK Qxi QdP Qcw QSd QaaN QaQw.
Import Qva QaTm QamM.
Import Qa3v Qc9S Qc9U Qb5O.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation cut := (before_mark YeW YoI).

Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".

Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].

Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].

Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.

Local Example edits_checked:checked_frame_control YM1 allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof.
vm_compute;split;reflexivity.
Qed.

Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(Yp2 balance,One)).
Proof.
destruct balance;vm_compute;split;reflexivity.
Qed.

Theorem ordinary_edits_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YH<=w2n bo ->
(forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached YfP price Yrb u ->evaluate(Yrb,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(Yz9 _ _ _ _ _ Path)as(last & Before & Last).
destruct(YA3 _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu & Cu & Eu) & Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)].
split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yhf tx storage(Yl v));rewrite Fr;exact Eu.
}
assert(Calls:YlA cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y4Z YeW YoI s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yfo _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> & Name).
pose proof(YaN _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)].
}
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(Wprice en z val Inner Exec High Wu)].
exact(conj Lz(conj Cz(YaeA bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)].
split;[exact Lz|split;[exact Cz|]];unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty.
}
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply YafX;exact(Yaoq cut s pair p Sp).
Qed.

Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
inv s ->inv e /\
forall b len a,regions b len ->YA b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YA b len a ->
w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.

Theorem ordinary_edits_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) ->
(forall u v r,reached YfP price Yrb u ->evaluate(Yrb,u)=(Some(panSem.Return r),v) ->
watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.

Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed(fun _=>True)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(auto)ltac:(auto)ltac:(auto)Init Logic.I)).
Qed.
End Zone.
End Qc9V.

Module QdL7.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import QiI QdJ QasK QgC QbM QhA QrB.
Import QPk QgA QlC Qa4.
Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Import QQL Q3b QqA QbR Qba Qb4.
Import Qva QaTm Q1u.
Import Qa3v.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation body:=(Yh guestFn_get_code).

Section Code.

Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).

Local Abbreviation layout:= (Ycs bs pl rows n bo arr tx log buf extra(F:=F)).

Local Abbreviation addr:=(YE bs).

End Code.

Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group & _).
destruct(YoV input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Bs & _);rewrite Bs in Name;injection Name as <-.
pose proof(YuZ input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctY bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout(Own ltac:(lia))Key ltac:(lia)ltac:(lia)Run)as(L & Keep).
destruct(Yc0k input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor read_zone Cell Buf Early End
D Out Site Group Scan Run)as(_ & S).
exact(conj L(conj S Keep)).
Qed.

Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Zone.
End QdL7.

Module Qc9W.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qva QaTm Qabz.
Import Qa3v QdL7 Qc9S Qb5O.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.

Local Example checked_tail:checked_frame_control YM1 allowed checked_account_tail=true.
Proof.
vm_compute;reflexivity.
Qed.

Theorem ordinary_admission_suffix_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v) ->
(forall u v r,reached checked_account_tail s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L & C & W);split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v(f_equal(@memory _ _)Fr)W)].
}
assert(Calls:YlA checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L & Scan & W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz & Cz & Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);exact(conj Lz(conj Cz(DataWatch en z(f_equal fst Data)W))).
}
apply(Frame(Yl t)t eq_refl).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply YafX;exact(Yaoq checked_account_tail s pair p Sp).
Qed.

Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->
memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YA b len a ->
w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.

Theorem ordinary_admission_suffix_calls(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v r,reached checked_account_tail s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply Qf8.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.

Theorem ordinary_admission_suffix_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v,Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key
D Out Site Floor Cell Buf Early End DataWatch CodeWatch(fun u v r _ _ L Keep W=>PriceWatch u v L Keep W)Run Initial).
Qed.



End Zone.
End Qc9W.

Module QdL8.
 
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
Import Q9O Qabz QSd QaV1 QcvV Qf8 Qm8 Q1u QaaN QcD QqA QbR Qba Qb4.
Import Qva QaTm Qarf.
Import Qa3v QcmX QcOd Qb5O Qc9W.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation check := (Yh guestFn_check_transaction).

Local Abbreviation acct := (Yh guestFn_get_account).

Local Example first_check_lookup:Y7J=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof.
reflexivity.
Qed.

Local Example first_check_prefix:
prefix_target(Yfy "acct")[strlit "sender"]check=Some Y7J /\
arithmetic_prefix(Yfy "acct")check=true.
Proof.
vm_compute;split;reflexivity.
Qed.

Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor /\Yhf tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(YgP _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(Yjy _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(Y4V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YbyR input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YaN _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:Yhf tx storage en).
{ change(Yhf tx storage seen);unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory seen=memory s);exact Empty.
}
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia)
ltac:(lia)Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->Yhf tx storage u ->Yhf tx storage v).
{ intros u v Mem E;unfold Yhf,Yd5,Yj;rewrite Mem;exact E.
}
assert(CodeWatch:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->Yhf tx storage u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->Yhf tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(YoV input ctxt s0 k out _ u D Out Visit)as(block & Global & Key).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & BlockName & _) & _);rewrite BlockName in Global;injection Global as <-.
pose proof(YuZ input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
exact(YfEZ storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own
Key ltac:(lia)ltac:(lia)CodeRun Above Eu).
}
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->Yhf tx storage u ->Yhf tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h & _ & _ & H & _) & _).
exact(YaeA bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia)Above Eu(fun a L _=>High a L)).
}
destruct(ordinary_admission_suffix_observed(Yhf tx storage)input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out(Yn _ _ _ _ _ _ Site Next)ltac:(lia)Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest(conj Lm(conj Cq Em)))as(Lt & Ct & Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(Yhf tx storage(Yl t));rewrite Frame;exact Et.
Qed.
End Zone.
End QdL8.

Module Qc9X.
 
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
Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Import Q7U.
Import Qva QaTm QbHh.
Import Qa3v QcmX.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation account := (Yh guestFn_get_account).

Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall off,List.In off[48;56] ->Yj t pl off=Yj s pl off) /\
(forall off,List.In off[56;64] ->Yj t bo off=Yj s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C(Fit & Cover)Name Run Cut.
pose proof(YcZ1 s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=YcoC extra pl bo)in *.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)].
}
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len[R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia].
}
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv
D At Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_ & _ & Words).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yj;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End Qc9X.

Module QdL9.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p QsQ.
Import QabJ QaV1 QSd QcD.
Import QbHh Qalc QbPt QdZ.
Import Qva QaTm Qb4m.
Import Qa3v QcmX QcOd Qb5O Qc9X.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "acct").

Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out Yr5 p ->
caller_path YeW Yeo e Yr5 p ->lower<=clock e ->
w2n YF<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycs bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage p ->
exists bound,reached Yr5 p YoI bound /\
caller_path YeW Yeo e YoI bound /\
Ya bound(strlit "sender")key /\Ycs bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\Yhf tx storage bound /\
(Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->
YP1 p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.QabJ.shape_checks as(First & Pure & Slots & Shape).
destruct(Yzh mark YeW _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y4V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YQm YeW Yeo e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]YoI eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s))in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto].
}
rewrite(proj1 Ms)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
destruct(YDr input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(Ee:Yhf tx storage en).
{ change(Yhf tx storage s);unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty.
}
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(Ycuf input ctxt s0 k out _ en pl D Out Here Ord)as(nib2 & N2 & Nb).
rewrite Nib in N2;injection N2 as <-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D
(Yn _ _ _ _ _ _ Out Here)Nib Nb Sp ltac:(lia)Bo ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(YP1 p z pl bo);apply(Y9G p en z pl bo);[|exact Cells].
change(YP1 p s pl bo);split;intros off I;unfold Yj;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.



End Zone.
End QdL9.

Module QdMa.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import QaQw Qav4 Q8d Qa8q QsQ Qbo.
Import QSd QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.
Import QbgH QbHh Qalc QbPt QdZ.
Import Qva QaTm QcKK.
Import Qa3v Qc9U.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price(Yp2 balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YP1 s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(YcZ1 s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=YcoC regions pl bo)in *.
assert(Qh:query_owned reg key).
{ destruct Q as(F & Cover);split;[exact F|intros a W;destruct(Cover a W)as(b & len & R & In);exists b,len;exact(conj(or_introl R)In)].
}
assert(EF:forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,reg b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros en nib At Nib NB b len R;destruct(Ycuf input ctxt s0 k out _ en pl D Out At NOrder)as(other & Name & Bound).
rewrite Nib in Name;injection Name as <-.
destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia.
}
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg
D U P Out Price Site Bo Journal EF ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)
as(_ & LogStart & LogEnd & W).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold Yj;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End QdMa.

Module QdMb.
 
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
Import Q9O Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import Qav4 Q8d Qa8q QsQ Qbo.
Import QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.
Import QbgH QabJ QVK Qxi QdP Qcw QSd QaaN QaQw.
Import QamM QcKK Qalc QcvU Qih QdZ.
Import Qva QaTm Qb4o.
Import Qa3v Qc9V QdMa.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation cut := (before_mark YeW YoI).

Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached QG.entry_call start(YdF false)m ->reached(YdF false)m YfP price ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->YP1 s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>YP1 s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A & B);split;intros off I;unfold Yj;rewrite H;[exact(A off I)|exact(B off I)].
}
assert(Edit:forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name(L & Scan & Empty)Exec Time W.
apply(Y9G s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time).
}
assert(Blob:forall u v r,reached YfP price Yrb u ->evaluate(Yrb,u)=(Some(panSem.Return r),v) ->
watch u ->watch v).
{ intros u v r R Exec W;apply(Y9G s u v pl bo W).
pose proof(YdI7 input ctxt s0 k m u v r pl D AtM(Yn _ _ _ _ _ _ FromM R)Digit Exec)as Keep.
destruct Init as(((hp & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Keep;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init
(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End Zone.
End QdMb.

Module QdMc.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz QcvU Qih Qb4 QqA Qm8 Qf8.
Import Qva QaTm Qalc.
Import Qa3v Qc9W.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
reached QG.entry_call start(YdF false)m ->reached(YdF false)m checked_account_tail s ->
Yho start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
YP1 s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>YP1 s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A & B);split;intros off I;unfold Yj;rewrite H;[exact(A off I)|exact(B off I)].
}
assert(Code:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(YoV input ctxt s0 k out _ u D Out Visit)as(owner & Bs & Sk).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _);rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
apply(Y9G s u v pl bo Wu).
exact(Yfn2 u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia)Key ltac:(lia)Cr).
}
assert(Price:forall(u v:state 64 HostMemory.HostMemory)r,reached checked_account_tail s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(Y9G s u v pl bo Wu).
pose proof(YdI7 input ctxt s0 k m u v r pl D At(Yn _ _ _ _ _ _ Path Visit)Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Keep;
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
}
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key
D Out Site Floor Low Buf ltac:(lia)Tx Data Code Price Run(conj L(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_ & _ & W).
exact W.
Qed.
End Zone.
End QdMc.

Module QdMd.
 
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
Import Q9O Qabz QSd QaV1 QcvV Qf8 Qm8 Q1u QaaN QcD QqA QbR Qba Qb4.
Import QbHh Qalc QbPt QdZ Qih.
Import Qva QaTm Qb4n.
Import Qa3v QcmX Qb5O Qc9X QdMc.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation check := (Yh guestFn_check_transaction).

Local Abbreviation acct := (Yh guestFn_get_account).

Local Example first_check_lookup:Y7J=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof.
reflexivity.
Qed.

Local Example first_check_prefix:
prefix_target(Yfy "acct")[strlit "sender"]check=Some Y7J /\
arithmetic_prefix(Yfy "acct")check=true.
Proof.
vm_compute;split;reflexivity.
Qed.

Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
reached QG.entry_call start(YdF false)m ->reached(YdF false)m check s ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
YP1 s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(YgP _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(Yjy _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(Y4V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Ycuf input ctxt s0 k out _ seen pl D Out(Yn _ _ _ _ _ _ Site Seen)NOrder)as(nib & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YaN _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo Sponge ltac:(lia)Bo ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out(Yn _ _ _ _ _ _ Site Next)AtM(Yn _ _ _ _ _ _ FromM Next)Digit Pl Bo ltac:(lia)Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(YP1 s(Yl t)pl bo);rewrite Frame.
apply(Y9G s q last pl bo);[|exact Tail].
change(YP1 s mid pl bo).
apply(Y9G s en mid pl bo);[|exact Head].
change(YP1 s seen pl bo);split;intros off I;unfold Yj;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End Zone.
End QdMd.

Module QdMe.
 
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
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p QamM Qb4m Qarf QSd QaeQ.
Import Qalc Qb4n Qb4o QdZ Qih.
Import Qva QaTm Qaox.
Import Qa3v Qc9V QdL8 QdL9 QdMb QdMd.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfy "sender").

Local Abbreviation check := (Yh guestFn_check_transaction).

Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP p ->
caller_path YeW Yeo e YfP p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e /\
(forall m,reached QG.entry_call start(YdF false)m ->reached(YdF false)m YfP p ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->YP1 p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp & Cp & Ep).
destruct(YQm YeW Yeo e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")Yay9 Yr5 eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9p.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9p.YboW p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)).
}
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz & Cz & Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
assert(Re:reached YfP p Yr5 bound)
by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out(Yn _ _ _ _ _ _ Site Re)Tail Cut SB ltac:(lia)ltac:(lia)Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)
as(q & Seen & Way & Send & Lq & Cq & Eq & QWords).
pose proof(Yn _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YUW start p lower bo M(Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)
ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _(reached_root YfP p))as(Jp & _);rewrite J in Jp;injection Jp as <-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached YfP p check en)
by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value
D U P Out Here Run ltac:(lia)Rm(Yn _ _ _ _ _ _ From AtEn)Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(Y9G p q e pl bo).
+ apply(Y9G p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+ exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above
(conj Lq(conj Cq Eq))).
Qed.



End Zone.
End QdMe.

Module Qc9Y.
 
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
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Import Qn0.
Import Qann QLu Qame.
Import Qlq.
Import Qva QaTm QakZ.
Import Qa3v QdL0 QdMe.
 
Section Zone.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Example admission_sender_local:spine_slot YeW(strlit "sender")YfP=true.
Proof.
vm_compute;reflexivity.
Qed.

Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n YF<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
Yk8 bo arr pl rows n bs cells pre ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall plan,YhR pre plan ->forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
Ycs bs pl rows n bo arr tx log buf regions e /\
YnB e bs pl rows n bo arr tx log buf c dir floor(plan tx) /\Yhf tx storage e /\
Ya e(strlit "sender")key /\
(Yho start pl ->Ya9 start pl ->YP1 pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap plan SeedPre c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Tpre:lower<=clock pre)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YbfQ start pre m lower bs pl rows n bo arr tx log buf c dir floor plan SeedPre M B FreshSite U P Tpre Fresh(PreCats c InC)Group Scan)as Near.
pose(zone0:=plan tx:ReadZone).
clear Scan;assert(Scan:Qa3v.withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor)by exact Near.
assert(First:first_before(Yfy "price")YeW(YdF false)=Some YfP)by(vm_compute;reflexivity).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Bo.
}
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact Journal.
}
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site
Tail Cut BoP Jp ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Code Fit Q Sender Order(conj L(conj Cs(conj Sl Rt))))
as((Le & Ce & Ee) & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12(split;[assumption|]).
split;[unfold Ya;rewrite(YBr _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(Y9G pre m e pl bo(YgvS pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(Y9G m p e pl bo).
- exact(Ygvq input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia)Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(YUW start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch & entryLog & Before & EndLog & Names).
destruct(Names _ _(reached_root _ _))as(_ & _ & Named).
destruct(YoV input ctxt s0 k out _ p D Ro Site)as(owner & Owner & Key).
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & BsP & _) & _).
rewrite BsP in Owner;injection Owner as <-;rewrite Key in Named;injection Named as <-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia)Arr).
Qed.
End Zone.
End Qc9Y.

Module Qa3w.
 
Import Qaq.
Import Qag Qap Qy7.
Import QaA Qas QgA Qfc QaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfT QKV QavS Qht Qcp QY Qah Qb1 QarO Qan1 Qaeh Qns Qain QatY QWB QsF Qqv Qama Qaeq QKA Qy7 Qyc Qau Qc5 QbC Qce Qan Qbg QaE Qaj QaN Qfn Qast QaV QQ QdH QQP Qawr Qars Qard QarN QFo QP6 Qar6 QyY Q9P QCM Qab Qai Qbq QfU Qe6 Qawc Qao QJ QaW QavR Qm9 Qes QhK Qft Qaa QN QG Qaz Qam QdZ QDL.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=Yag(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=Yc5 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
opened_child_layout after frame ->reached Yax after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF call ->
YD call frame ->Yj call frame 112=Word msg ->Ysb call msg bs ->
Yj call frame 168=Word w ->YzE call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(YaF,call))) ->scan call ->
(forall q name xs u p loc sh r z,
Yyh name=true ->name<>strlit "memcpy" ->Y00 q name=true ->
YJ q name xs ->reached YaF call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YD sub frame ->
scan sub ->scan z /\forall a,YiS pl bo a ->memory z a=memory sub a) /\
forall gate,reached YaF call Yy6 gate ->YaqV gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall(FieldCall & HeadCall)MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Mc);apply(Yca call frame _ Mc(proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
Yyh name=true ->name<>strlit "memcpy" ->Y00 q name=true ->
YJ q name xs ->reached YaF call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YD sub frame ->
scan sub ->scan z /\forall a,YiS pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(YbQ YaF call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(YaN _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(YcUc start u q xs lower M(Yad _ _ _ D)U P H Seen TimeU)as Arena.
exact(Yfvg u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)Arena En Ex Out Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo). }
pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
pose proof(YbQ q u q u name xs p loc sh(reached_root _ _)H En)as Called.
refine(YfQr u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)W NoCopy OtherName H En Ex Out ltac:(lia)Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ V(Yn _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(YlI bs ltac:(lia))as KeyStart.
exact(YeNs input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(Yn _ _ _ _ _ _ Root Rel)Nw Bound Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(Yn _ _ _ _ _ _ Called It)as FromCall.
pose proof(Yn _ _ _ _ _ _ V FromCall)as Nested.
pose proof(YbQ YaF call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(YeNp a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia)Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(YeNc start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(Yn _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a D Origin After)Ec R Good Gr). }
assert(ColdOrWarm:((tab=QfT.Ysz \/tab=block_reads) /\YbFN a bs) \/
tab=warm_addresses \/~YbFN a bs).
{ destruct(classic(YbFN a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(YeNb a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global Nested))ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(YaPP q name xs W Outer H).
exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ Mc V))W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=QfT.Ysz \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:YWz q=true).
{ pose proof(Yb4Z call u frame msg bs q name xs(proj1 Mc)Active
(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H)as Cold.
change(Yb6q q=false)in Cold;unfold Y00 in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(YWz q);auto;discriminate. }
apply Away;subst inner;exact(YdNr call u a frame msg bs q name xs p loc sh _(proj1 Mc)Active
(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl).
assert(Keep:forall a,Y6Y frame msg w a ->memory gate a=memory call a).
{ refine(proj2(Yfp2 call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns Mc Active(proj1 Layout)Cells Ext ltac:(lia)_ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen(Gr & Words)Equery RunQ FlowQ.
unfold Ycfx in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(Yb4Z call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(Ydsx call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(YbQ YaF call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(YaN _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:YD(set_locals l1(dec_clock us))frame).
{ unfold YD;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mc)dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(Yyt us(set_locals l1(dec_clock us))bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto)Gr). }
destruct(Yc4B qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(Yc4y qs fn argv Primary HereQ)as(NameQ & ->).
destruct(Ycvk us fn b1 l1 sh1 ptr(strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:Yj(set_locals l1(dec_clock us))msg 152=Word w).
{ unfold Yj;change(memory us(msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(YlI bs ltac:(lia))as KeyStart.
assert(Frames:forall a,Y6Y frame msg w a ->memory t1 a=memory us a).
{ refine(YeTb input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(Yn _ _ _ _ _ _ Global Inside)Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout)SlotQ ltac:(lia)Ext Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd
Pl Bo KeyBo KeyArr ltac:(lia)U P _ _ _ RunQ FlowQ ltac:(lia)SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner0 u1 D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read u1 pl D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(YeNt start after depth u1 frame(proj1 M)
(Yn _ _ _ _ _ _ Root To)Eq Layout(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold YzE,Yj in *;split;[|split];
rewrite Keep by(unfold Y6Y;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F)bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
YZ s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
YZ s bs tx msg fence first
(Yag(fun b len=>base b len \/ (b=bo /\len=Yc5 bo arr))packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l[[Base | (-> & ->)]|(-> & ->)]Seg.
+ exact(Avoid _ _ _ _(Sub _ _ Base)Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold Yc5,YS in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len[[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _(Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold Yc5 in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End Qa3w.

Module Qb5P.
 
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import QavX QZB Qaiq Qair QaCO.
Import Qawt.
Import Qay9 QpP.
Import QatG.
Import QN6 QWB.
Import Qa2 Qau Qaj Q8g.
Import Qft Qag Qmc Qdd.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Import QtM.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import QtM.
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

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QdZ.
Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Import QtM.

Import Qaub QV8 QFo QLQ Qzv QKu Qazu.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaU r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry /\Yc4 entry tx ->(live t /\Yc4 t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log entry ->YoW entry tx fence ->
Yep tx log t /\YoW t tx fence).
Proof.
intros D start U Pa Origin Root(Fr & _ & rec0 & Cur & Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y4L entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:Ya9 start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y65 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(Yhk after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next & Hn & Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjH entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YFU _ depth(proj1 M)To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YadZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Qb5P.

Module QaOS.
 
Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->Data frame call ->
Data frame y /\forall w,Yj after frame 168=Word w ->YzE after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,Yit frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YG frame ->Yj after frame 112=Word msg ->
Yc8 after frame msg ->Ysb after msg bs ->
YOT after msg stop ->w2n stop<=scratchStart ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w & Ev & Slot & Handle)Recipient(w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YD depth frame)by(unfold YD;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:Ysb en msg bs /\Yj en frame 168=Word w /\YzE en msg w).
{ refine(Ydsy depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold Yj in *;rewrite Mem;auto.
- unfold YzE,Yj in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YaAE depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbQ YaX depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaN _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(YafO depth x frame msg te q(proj1 Md)Cur
(Yca depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:YD c frame)by(unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbN _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End QaOS.

Module QaYe.
 
Import QaD.
Import QaM5 Qbsn Qalz Qalh.
Import Qf8.
Import QbZz Qaz6.
Import QaXg QavX QbZA QZB.
Import QbZC QdI.
Import Qd7.
Import QbZE QaOI QaDV.
Import Qay9 QpP.
Import Qbsm QbZF Qau.
Import QbUp Qa0f.
Import QatG QbK9 Qcr Qh5.
Import Qazq QXd QbZH.
Import QbxH Qah Qba.
Import Qb5P QwC.

Import Qazu QbZI Qby QCM QaA Qas.
Import QtM.
Import Qih.
Import Qbso.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QtM.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN Q9P Qht Qcp QQP QaE Qawr Qast QFo Qy7 QHM QHN.

Import Qawc Qain QavR QavS QatY Qal7 QN5 Qan1 QarO Qars Qama QbC.
Import Qap.

Import Qagl Qzv Q5V.
Import QAV.
Import QakU Qajs Qagx Qar Qaq QYx Qaio Qa3 QKu Qalv QIq QDZ.
Import QbZK Qaub QaIa.
Import QaPx QaOS QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.

Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QbP1 QOr QadC Qdp QlG QbDF Qay6 Qes.
Import QbUq QbUr QbZL Qagk QaRf QdP Qa3 Qzv QLQ Qqw.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->Yho start pl ->w2n YF<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->Ysb after msg bs ->
YOT after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
Yc4 after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth & ToDepth & EqDepth & ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyt after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(YaTl call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(YaTm written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Yacg head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(Y4X frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\Yc4 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)x /\Yc4 x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Ykn owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygk head Ymj sc ->
QJ.entry_call sc(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach Ymj sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\Yb5 20(Ykn owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q & Path)En Run Fin live(Old & J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YD u frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Ybum after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yacg head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:YZ y bs tx msg fence first owns).
{ exact(Yd4 y bs tx msg fence first(Ykn owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycy call b entry ->mapped entry ->
(forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Ycy=true)Inside));exact Key. }
assert(Child:YD x frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ sub bs tx msg fence first Kx /\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _(YkU ?field)_ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=Ykn owns selected in YKo f=true ->List.In f loop_readers ->
lreach Ygk head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(Ya53 f)key /\Yb5 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YbnG entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygk head Ymj sc ->P sc ->
lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key /\Ext key y /\Yb5 20(Ykn owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YbAK sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPL Path0)En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Ybyk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YboM head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y46 check[Ytu;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Ykn owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YD u frame)by(unfold YD;rewrite G;exact Active).
destruct(Yps f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Ybof head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YbBq f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->Yc4 x tx ->(live y0 /\Yc4 y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YaVJ _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yaig m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcG u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaN _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH & Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End QaYe.

Module Qaan.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QaYe QaOS QZw QtM QPG QaIa QdH.
Open Scope N_scope.
Lemma Ytf {F}(p:state 64 F):reached Yax p preparation p.
Proof. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. Qed.

Import QaH.
Import Qay.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition prepared_data(s:S)frame(raised:bool):=
live_child_cache s /\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition YaC5(after:S) (frame:word 64):=
(forall depth,reached preparation after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached preparation after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF en ->
YD en frame ->Data frame en ->
Ysb en msg bs /\
forall gate,reached YaF en Yy6 gate ->Data frame gate ->YaqV gate frame msg).

Lemma YdM7 input ctxt s0 k(after depth finish:S)frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YD after frame ->mapped depth ->
reached preparation after YaX depth ->Yx depth=Yx after ->
evaluate(YaX,depth)=(Ydq raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->
YaC5 after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq Body Time L F Region Scan0 Order(Auth & Plain).
pose proof(Yn _ _ _ _ _ _(Ytf after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YD depth frame)by(unfold YD;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Yca depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 M);
apply(Yca depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:Yaf(Ydq raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)
as(G & Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
depth finish _ M Ev Rec Cells(conj Scan0(conj(proj2 L)F))Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YD call frame).
{ unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yam _ _(proj1 active_writer_table)YaX depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YDU in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At0 Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(YafO depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbQ YaX depth site x _ args YaF ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur Data0)as(Recipient & Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+ pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbQ YaX depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbQ YaF call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last QfT.Ysz fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QfT.Ysz
Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

Theorem Ya7o input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YG frame ->Yj after frame 112=Word msg ->
Yc8 after frame msg ->Ysb after msg bs ->
YOT after msg stop ->w2n stop<=scratchStart ->
evaluate(preparation,after)=(None,last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
QaEm.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
YaC5 after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w & Ev & Slot & Handle)Recipient(w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To0 Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
pose proof(Yn _ _ _ _ _ _(Ytf after)To0)as To.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To0 Same Entry Active Init.
pose proof(Yn _ _ _ _ _ _(Ytf after)To0)as To.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YD depth frame)by(unfold YD;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:Ysb en msg bs /\Yj en frame 168=Word w /\YzE en msg w).
{ refine(Ydsy depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold Yj in *;rewrite Mem;auto.
- unfold YzE,Yj in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YaAE depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbQ YaX depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit;pose proof(Yn _ _ _ _ _ _ To0 Inside)as Hit0.
pose proof(YaN _ _ _ _ Hit0)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(YafO depth x frame msg te q(proj1 Md)Cur
(Yca depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:YD c frame)by(unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbN _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ To0 Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.

 
Theorem ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
evaluate(preparation,p)=(None,s) ->cut<=clock s ->
ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop s /\
transfer_fields s msg tx fence child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop) /\YD s child.
Proof.
intros D start U P Root(Orders & Origin & Names & (Layout & Link & Handles & Msg & _) & Live & Fields & Scan0 & (Recipient & Target) & Rows & Storage & Fee)Run Time.
destruct Orders as(Digit & Nib & SpPl & PlBs & KeyBo & KeyArr & ArrBuf & BufTx & Geo & BsKey & KeyLog & Room & Span & Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc5(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ykg _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop & _).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Ya7o start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
destruct(YaQ YI preparation p)as(work & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp & _ & Bp & _).
assert(Keep:forall q:S,Yx s=Yx q ->memaddrs q=memaddrs p ->be q=be p ->mapped q ->YD q child ->
QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start q ->
transfer_fields q msg tx fence child owns ->
ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop s /\transfer_fields s msg tx fence child owns /\YD s child).
{ intros q Eq Dq Bq Mq Aq Lq Fq.
split;[exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns q s Pack Room Mq Eq ltac:(now rewrite Dp)ltac:(now rewrite Bp)Lq)|split].
- exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns q s child Lq Eq ltac:(now rewrite Dp)ltac:(now rewrite Bp)Fq).
- unfold YD;rewrite(f_equal snd Eq:globals s=globals q);exact Aq. }
destruct(YCh p s work(proj1 Ma)Run W)as[(Same & _)|(depth & finish & v & j & _ & Entry & Body & _ & Same & _ & _ & To)].
- exact(Keep p Same eq_refl eq_refl Ma Active Live Fields).
- pose proof(Yn _ _ _ _ _ _(Ytf p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaX depth YaF en ->Yf0 en(child+n2w 112)%w).
{ intros en Hit.
destruct(YcH _ _ _ U P)as(Up & Pp).
refine(Yue start p depth en cut child _ M(Qau.Yad _ _ _ D)Up Pp
(Yn _ _ _ _ _ _ Root(Ytf p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdM7 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth finish child false v
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry Body ltac:(lia)
(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)Region
(Yyt p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0)Order Sites)as(Gf & Ff).
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(Keep finish Same ltac:(now rewrite Df)ltac:(now rewrite Bf) (YP _ _ _ _ Body Md)_ Gf(Ff eq_refl)).
unfold YD;rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Entry:globals depth=globals p);exact Active.
Qed.
End Qaan.

Module Qaiw.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.

Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
 
Lemma YaEk input ctxt s0 k cut(p s z x:state 64 HostMemory.HostMemory)child hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->cut<=clock x ->
reached Yax p Ycq x ->
evaluate(Ytn,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->
YD s child ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
globals x=globals s /\table_heap_frame s x hp hp /\Yj x child 112=Yj s child 112 /\
exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Rp Prep Time PX Store Same(snap & Snap)Active Hp Align High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YcH _ _ _ U P)as(Up & Pp).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(YP _ _ _ _ Prep Mp)as Ms.
pose proof(f_equal snd Same:globals z=globals s)as Gz;pose proof(f_equal fst Same:memory z=memory s)as Mz.
pose proof(path_mapped _ _ _ _ Mp PX)as Mx.
assert(RX:reached QG.entry_call start Ycq x)by exact(Yn _ _ _ _ _ _ Rp PX).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
assert(Gl:globals x=globals s)by congruence.
assert(ActiveX:YD x child)by(unfold YD;now rewrite Gl).
destruct(YUF input ctxt s0 k cut x child D Up Pp RX Time ActiveX)as(rec & Fr & Key & Floor & Gap).
rewrite Gl in Key.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w)).
{ apply Ydy;rewrite Gz;exact Key. }
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbE _ _ _ _ _ _ Ea Ew Store)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Prep)as(_ & _ & Bs & _).

assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact Gl|split].
- constructor;try assumption;try lia;try now rewrite Gl.
+ unfold Yo;now rewrite Gl.
+ rewrite(proj2 Mx),(proj2 Ms);reflexivity.
+ rewrite(Qbg.reached_byte_order _ _ _ _ PX),Bs;reflexivity.
+ intros a Low;rewrite <-Mz;apply Keep;intro Eq;subst a.
change(w2n hp<=scratchStart)in High;rewrite Yq in Low by lia;lia.
- split.
+ unfold Yj;rewrite <-Mz;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+ exists rec;rewrite Gl;exact(conj Key(conj Fr(conj Floor Gap))).
Qed.

 
End Qaiw.

Module Qb5Q.
 
Import Qalh Q0t QrK Qj8 Qa7w QZG QpP QfN Qf8.
Import QtM.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import QtM.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.
End Qb5Q.

Module Qb5R.
 
Import Qalh Q0t QrK Qj8 Qa7w QZG QpP QfN Qf8.
Import QtM.
Import Qft Qag Qmc Qdd.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Import QtM.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import QtM.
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

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qes Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QZ QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth YaF en ->reached YaF en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaU r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec & _ & rec0 & Cur & Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y4L s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:Ya9(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ykg).
pose proof(Y65 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjH s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)
Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore
(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YaFa input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd4 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+ split.
* destruct(YU4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(YNH t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
* destruct(YFU _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Ya1s input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qb5R.

Module QbAW.
 
Import QZw Qalh QbAJ QbuV QbAK Qa7w Qbka Qb5Q Qb5R QaD.

Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import Qaan Qjn QaQ.

Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YD after frame ->mapped depth ->
reached preparation after YaX depth ->Yx depth=Yx after ->

w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->
YaC5 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
QaZc.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
Yj after frame 112=Word msg ->
forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_ & Plain)Auth NZ.
pose proof(Yn _ _ _ _ _ _(Ytf after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YD depth frame)by(unfold YD;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Yca depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 M);
apply(Yca depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YD call frame).
{ unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yam _ _(proj1 active_writer_table)YaX depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YDU in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(YafO depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yj in *;rewrite Mem;exact NZ)
ltac:(unfold Yj in *;rewrite Mem;exact Env)ltac:(unfold Yj in *;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbQ YaX depth site x _ args YaF ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+ pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbQ YaX depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbQ YaF call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last QfT.Ysz fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QfT.Ysz
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

End Tail.
End QbAW.

Module Qakq.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QaYe QaOS QZw QtM QPG QaIa QdH.
Open Scope N_scope.
Import QPG Qaan QbAW QaYe QaM5 Qalh Qalz QZw QaOS QaH Qay QMY Q1o QIR.

 
Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
evaluate(preparation,p)=(None,s) ->cut<=clock s ->
Yep tx log s /\YoW s tx fence.
Proof.
intros D start U P Root(Orders & Origin & Names & (Layout & Link & Handles & Msg & _) & Live & Fields & Scan0 & (Recipient & Target) & Rows & Storage & Fee)Run Time.
destruct Orders as(Digit & Nib & SpPl & PlBs & KeyBo & KeyArr & ArrBuf & BufTx & Geo & BsKey & KeyLog & Room & Span & Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc5(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ykg _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop & JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Ya7o start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,Yep tx log q /\YoW q tx fence ->YZ q bs tx msg fence first owns ->
Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->Yep tx log s /\YoW s tx fence).
{ intros q(Fq & Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaQ YI preparation p)as(work & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp & _ & Bp & _).
destruct(YCh p s work(proj1 Ma)Run W)as[(Same & _)|(depth & finish & v & j & _ & Entry & Body & _ & Same & _ & _ & To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(Yn _ _ _ _ _ _(Ytf p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaX depth YaF en ->Yf0 en(child+n2w 112)%w).
{ intros en Hit.
destruct(YcH _ _ _ U P)as(Up & Pp).
refine(Yue start p depth en cut child _ M(Qau.Yad _ _ _ D)Up Pp
(Yn _ _ _ _ _ _ Root(Ytf p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth
(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD & StorageD).
assert(LiveD:QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)
by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA depth msg)
by exact(Yyt p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YD depth child)by(unfold YD;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)
depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
destruct End as(DataF & JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Qakq.

Module QatS.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.

Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.

Import QaD.
Import QrF QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Qaiw Qakq Q99 Qajj.
Import QVP.

Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.


Import QLk QalI.
 
 
Definition YaF5:list mlstring:=List.cons(strlit "bal_accounts")(List.cons(Yae false)List.nil).
Definition no_builder_init(f:mlstring):bool:=(Yar7 f &&negb(bool_decide(f=strlit "bal_init")))%bool.
Definition YhWy(key:mlstring):bool:=
(List.forallb(Qah.entry_ok key no_builder_init)(functions guestAst) &&
List.forallb(fun c:prog 64=>keeps_key key no_builder_init c)
(List.cons Yax(List.cons preparation(List.cons start_call(List.cons Ytn List.nil)))))%bool.
Example catalog_name_checks:List.forallb YhWy YaF5=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaF4(root q:prog 64)(s t:S)key:
List.In key YaF5 ->List.In root(List.cons Yax(List.cons preparation(List.cons start_call(List.cons Ytn List.nil)))) ->
code s=Yi ->reached root s q t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Key Root C At.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks key Key)as K;apply andb_true_iff in K as[Closed Roots].
exact(proj2(Yam _ _ Closed root s q t C(proj1(List.forallb_forall _ _)Roots root Root)At)).
Qed.
Lemma YbDJ(root:prog 64)(s t:S)key r:
List.In key YaF5 ->List.In root(List.cons Yax(List.cons preparation(List.cons start_call(List.cons Ytn List.nil)))) ->
code s=Yi ->evaluate(root,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Key Root C Run.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks key Key)as K;apply andb_true_iff in K as[Closed Roots].
exact(Yao _ _ Closed(root,s)C(proj1(List.forallb_forall _ _)Roots root Root)r t Run).
Qed.
End QatS.

Module QafW.
 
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
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 Qaby QpX Qrw.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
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
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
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
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 Qb2 QvS QwD QY QahM Qkq Qb7 Qdh QuC QvU Qej QanD QCK QQn QeP Qk4 QcB QaM QkF QpZ Qfr Qkx Qo4 Qqh Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qa8 QNW QiK.


Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 Qau QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import panSem.
Import QEd QazF QET Qhi Qb4 Q6h Q7Z Qje QkL Qlv QcU Qih QMI Qlz Qg6 QadT QgF Qps QXr Qasb Qag1 QX3.
Import QaQ Qb2.
Import Q7f.
Import QTu.
Import QLS.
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
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB Qax3 Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qms Qaok QY QiK QNW Qa8.
Import Qzg Qap8 Qarh QeW.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw QAS Q8j.
Import panSem.
Import Qps QXr Qasb Q7f Q8j.
Import QUZ QMw QaFs QaB5 QaBr.
Import Qlo.
Import panSem.
Import panSem.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
Import Qbd.
Import Qaz.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qb4.
Import Qgh.


Import Qcs.


Import QKt.
Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq.
Import panSem.
Import QtG Qab7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import QafC.

Import QakK Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Local Opaque evaluate.


Import QWj Q7x Qms QCA QNW Qzg QpZ QaaC Qxb QiK Qam Qaok Qam5.


Import Qn2 Qlq Qmr Qva QhA QcH QcX QeW QYA QEm Qbst Qcmw Qcxw Qcxv Qcxu Qc9Y QbUA Qb5G QTu QLS Qawd Qbp6 QbAp QbDR.
Import Qawu QdU QdJ Qjj QiI Qar Qa4 Qaq QbX QatS.

Import Qig.
 
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example transaction_heap_mark:
forallb(YaE QYt.YuM Qct.writer_family)(functions guestAst)=true /\
forallb(YaE QYt.YuM Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhiZ {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yar s ->
forall hp,Yo s hp ->aligned 3 hp.
Proof.
intros M B At hp H.
destruct(YAX QYt.YuM(proj1 transaction_heap_mark) (proj2 transaction_heap_mark)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
start s Yar M B ltac:(vm_compute;reflexivity)At)as(q & Hq & _ & _ & Al).
pose proof(eq_trans(eq_sym H)Hq)as E;injection E as <-;exact Al.
Qed.

 
Lemma region_kept {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area hp top(lo:N):
mapped s ->YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
lo<=floor ->lo<=w2n arr+128 ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YdE t directory area.
Proof.
intros M Group(h & ps & rs & zs & Dir & Snap & Ix & Floor & Bound & Regions & Reads)H T Grow Dom Byte LoF LoA Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as ->.
assert(Pieces:forall b len,Yea s hp directory ps rs zs b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[Lo Hi].
pose proof(Yun s hp directory ps rs zs floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(YmL s hp directory ps rs zs Dir b len Piece);apply Keep;lia. }
pose proof(YoN s t hp top directory ps ps rs zs Dir M Dom Byte T
Grow(or_introl eq_refl) (Names _(or_introl eq_refl))Pieces)as DirT.
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs H Block Tx Full)as(index & Global & _ & Low & Ready & _ & _).
exists top,ps,rs,zs;split;[exact DirT|].
apply(Yaqr s t hp top directory ps ps rs zs area index Dir Reads Pieces Global
(Names _(or_intror(or_introl eq_refl)))Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Content Grow Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yc1 s hp index b len(conj Base(conj Width(conj Wide Content)))Seg)as(Sl & Sh).
apply Keep;lia.
Qed.

 
Definition later_words(s t:state 64 HostMemory.HostMemory):=
(exists hp top,Yo s hp /\Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
memaddrs t=memaddrs s /\be t=be s /\
forall k,List.In k[strlit "ws";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Local Example environment_keeps_ws:keeps_key(strlit "ws")Ydm QEz.Yeo=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yadf input ctxt s0 k lower high sc e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ynu start lower ->Ygd start lower ->
YEz start sc e high ->lower<=high ->
exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\
forall t,later_words sc t ->YdE t dir(YcO(YhE t)tx).
Proof.
intros D start U P Systems Txs((pr & md & _ & _ & _ & _ & _ & _ & Warming & KeepW) & pre & m & first & bs & pl & rows & n & bo & arr & ws & cells & Path0)Raise.
assert(Path:Y2E start pre m e first lower bs pl rows n bo arr ws cells).
{ destruct Path0 as(A1 & A2 & A3 & A4 & A5);exact(conj A1(conj A2(conj A3(conj(N.le_trans _ _ _ Raise A4)A5)))). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof Path as(Root & Fresh & Route & Cut & Mf & Prior & Receipt & Encoded & Sponge & Ex & Cells & (Out & Cats) & Ptr & Gap).
pose proof Ex as(cell & InC).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Route))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tp.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by lia.
destruct(Ya0U input ctxt s0 k pre lower D U P Systems Txs Root Time)
as(b & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & cell1 & _ & _ & _ & _ & Places & SpBs & _ & (((Cat & Cache & Link & Reads & _) & _) & _)).
pose proof(proj1(proj1(Cats cell InC)))as G.
pose proof(proj1(proj1 Cat))as G1.
rewrite G1 in G;injection G as ->.
assert(arr1=arr).
{ pose proof(proj1(proj2 Cat))as(i1 & h1 & k1 & l1 & w1 & t1 & _ & _ & _ & _ & _ & _ & _ & _ & (B1 & _ & _ & F1) & _).
pose proof(proj1(proj2(Cats cell InC)))as(i2 & h2 & k2 & l2 & w2 & t2 & _ & _ & _ & _ & _ & _ & _ & _ & (B2 & _ & _ & F2) & _).
rewrite B1 in B2;injection B2 as ->.
destruct(F1 56 arr1(or_introl eq_refl))as(_ & _ & C1);destruct(F2 56 arr(or_introl eq_refl))as(_ & _ & C2).
rewrite C1 in C2;now injection C2. }
subst arr1.
assert(ArrLo:w2n YF<=w2n arr+128).
{ pose proof(proj1(proj2 Cat))as(i1 & h1 & k1 & l1 & w1 & t1 & _ & _ & _ & _ & _ & _ & _ & BoArr & _).
pose proof Places as(b2 & _ & _ & _ & _ & _ & _ & _ & KeyLo & BoLo);lia. }
destruct(YTw _ _ start pre lower ProofBatch0119.Qawu.transaction_output_observer M Base U P Root Time)
as(other & init & Bo & Init & Ptr0 & To).
pose proof(YbBX start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Link)as LiveIndex.
destruct(YbTr input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p & Head & Tail & Tpr & Live).
set(pin:=(fun w it=>YaA pre w it):CachePin).
assert(Pinned:forall world item,Yba start world ->
(exists hp,Yo pre hp /\YbR pre hp world item) ->YaA pre world item).
{ intros world item(Lw & _) (hp & Hp & Wc);exists hp.
split;[exact Hp|split;[exact(YhiZ start pre M Base Root hp Hp)|split;[|split;[|exact Wc]]]].
- pose proof(proj1(proj2 Cat))as(i1 & h1 & k1 & l1 & w1 & t1 & Hh & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (q & Hq & Rq) & _) & _).
pose proof(eq_trans(eq_sym Hp)Hq)as E;injection E as <-;exact(proj2 Rq).
- refine(N.le_trans _ _ _ _ Lw);vm_compute;discriminate. }
pose proof(@fresh_cache_price_at pin input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>@prior_cache_allocate pin start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(@catalog_entry_prior pin input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To(Cats cell InC)J Pinned Cache)Active)
Head Tail Tpr Live)as Price.
destruct(@admission_to_environment_cache pin input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live(YcA0 input ctxt s0 k lower D U P YcaB)Price)
as(tx & log & buf & Ts & J & (_ & world & item & (LivePre & LowW) & CacheE & _ & _ & _) & _).
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Route Cut Mf Prior Receipt Encoded
Sponge Ex Cells(conj Out Cats)Ptr Gap(YcO(YhE pre))Reads cell InC)
as(tx1 & log1 & buf1 & dir & floor & key & storage & _ & _ & _ & _ & _ & FloorB & _ & _ & _ & (Active & _ & _) & Region & _).
pose proof Active as(he & os & fs & He & _ & _ & _ & TxH & _ & Ts1 & _).
rewrite Ts in Ts1;injection Ts1 as <-.
destruct Warming as((eh & top0 & Eh & Tsc & Span0) & WarmPath & DomW & ByteW & KeysW).
pose proof(eq_trans(eq_sym He)Eh)as Eq0;injection Eq0 as <-.
assert(DirE:FLOOKUP(globals e)(strlit "bal_accounts")=Some(ValWord dir)).
{ destruct Region as(h & ps & rs & zs & Dr & _);exact(proj1(proj2 Dr)). }
pose proof(cut_path_reaches _ _ _ _ _ Route)as ToE.
assert(Me:mapped e).
{ refine(path_mapped _ _ _ _(YP _ _ _ _ Fresh(path_mapped _ _ _ _ M At))ToE). }
exists tx,dir;split;[exact(eq_trans(KeysW(strlit "ts") (or_introl eq_refl))Ts)|split;[exact(eq_trans(KeysW(strlit "bal_accounts")ltac:(right;cbn;tauto))DirE)|]].
intros t((hp & top & Hsc & Ht & Al & Span & Words) & Dom & Byte & Names).
pose proof(eq_trans(eq_sym Hsc)Tsc)as Eq1;injection Eq1 as ->.
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n he ->memory t a=memory e a).
{ intros a La Ha;rewrite Words by lia;exact(KeepW he a He La Ha). }
assert(World:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals e)(strlit "ws")).
{ rewrite Names by(cbn;tauto).
exact(proj2(Yam(strlit "ws")_(proj1 ws_pointer_after_init)QEz.Yeo _ _ _(proj1 Me)environment_keeps_ws WarmPath)). }
assert(LiveT:YaA t world item).
{ exists top;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[destruct LivePre as(_ & _ & _ & _ & Lo & _);exact Lo|]]]].
refine(Yh4 e t tx top world item CacheE ltac:(lia)World(eq_trans Dom DomW) (eq_trans Byte ByteW)_).
intros q len a Rg In;pose proof CacheE as(_ & _ & _ & WT & Ready).
assert(Sp:w2n world<=w2n q /\w2n q+len<=w2n tx).
{ destruct Rg as[(-> & ->)|Seg].
- pose proof(Yc1 e tx item(Yv item)88 Ready(or_introl(conj eq_refl eq_refl)));lia.
- pose proof(Yc1 e tx item q len Ready Seg);lia. }
unfold YA in In;apply Keep;lia. }
refine(YaGZ t dir _ _ _(region_kept e t bs pl rows n bo arr tx log1 buf1 cell dir floor _ he top(w2n YF)
Me Active Region He Ht ltac:(lia) (eq_trans Dom DomW) (eq_trans Byte ByteW)_ _ Keep _)).
- intros q len(Lq & Ar);exact(conj Lq(YbhR pre t world item q len LivePre LiveT Ar)).
- lia.
- exact ArrLo.
- intros g I;rewrite Names by(cbn in I |- *;tauto);apply KeysW;right;cbn in I |- *;tauto.
Qed.
End QafW.

Module QbAX.
 
Import lemmas.
Import QAw QSR QIR QMY QrK Qj8 QaD.
Import QVP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YH<=w2n tx.
Definition depth_journal(s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
Yep tx log s /\(untouched_message msg)s tx fence.

Lemma depth_journal_frame(s t:S):
YG ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)
(message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)
(fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdX YaX en depth_journal YaX).
{ refine(YbdT en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbQ YaX en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.

End Words.
End QbAX.

Module Qc9Z.
 
Import QaD.
Import QRk Qalh QSR QrK Qj8.
Import QVP QbAX.
Import QKV Qan1.
Import Qaz3 QaA6 QbC Qh5 Qbc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q7n Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import Qbe Qan3 QT QalS QAV Qqv Qbw QaE Qbr QQ QMe Qab QJ Qag Qd1 QN Qik Qam.

Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import QAw QadI QatF QFo Qno Qtf QaW.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaF,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaF en Yy6 gate ->P gate ->YaqV gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yyh f=true ->f<>strlit "memcpy" ->YJ site f args ->
reached YaF en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St)hp top i Hi AA AK A B C Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)
_ _ Dom Byte _ LogBefore Count
(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yad5 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+ refine(YwK s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,
R fence(w2n first-w2n fence) ->
reached YaF en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->YdX root initial(Live R)q) ->
site_invariant_check(fun q=>extra q ||YaAS q)(fun q f=>outside_copy f &&mark q f)root=true ->
YdX root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Ya6c root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms(Ydf no_reads YgZ q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:YD s ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaGL _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yavj en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT YVO YnV dispatch_writer_exclusion YaF FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaqU _ _ Frame)as(i & Inside & ->).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ysh s t _ _(ev+n2w i)%w scratchStart Ms(Ydy s _ ev i SiteEv)
ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT Y3e YnV dispatch_frame_nested YaF FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w & ->).
unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ydy s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:YD x ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbP 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcG x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yae3 x y args body ls rt ret(proj1 Mx)Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h(Yaa h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymq h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(Ya3Q f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YgH body(set_locals ls(dec_clock x))a(proj1 Mx)
(Ya2n x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
* exact(YgH body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YSz x _ _ _ _ _ ev _(proj1 Mx)Cur(YZP ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+ pose proof(YbQ YaF en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur
(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:YdX YaF en P Yy6).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(Ybd1 s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yaa h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymq _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YP _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yaa h(n2w 24))in *.
set(R:=Yag owns h top).
assert(Expanded:YZ mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymq _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:YaAp mid ev msg).
{ exact(Ya15 s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yj8 mid site x ->YNV site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yj8(fun _=>false)YNV(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(Yd4 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:YdX YaF en P YaF).
{ refine(Check owns en YaF copy_leaf Y00 Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.

End Words.
End Qc9Z.

Module Qc90.
 
Import Qalh QSR QrK Qj8 QaD.
Import QVP QbAX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QAw QadI QatF QiN QfU Qaa Qao Qak Qap QY Qbo Qbg.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:
mapped en ->Yf0 en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaF en site x ->YJ site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YaPJ _ _ _ Here(or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(Yaqc x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(Y2X call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top
(N.le_refl _)_ _ D B _ LogBefore _
(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHT call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(YwK call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.

End Words.
End Qc90.

Module QcOe.
 
Import alignment.
Import QS0 QaSL Qalh QMY QIR QaV4 QrK Qb5 Qck QbT Qf8.
Import QVP QbAX.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr side bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaCm s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed & Fee & St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->mapped x ->
(field=QfT.Ysz \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z(Some true)YaC dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.

End Words.
End QcOe.

Module Qc91.
 
Import Qalh QSR QrK Qj8.
Import QbAX.
Import Qbka.
Import QVP QcOe.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:
mapped en ->YG ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
Yyh(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->
reached YaF en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YD call ev ->P call ->
YD en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(YaPP q _ args W Outer Here eq_refl). }
unfold YNV in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Ya3D q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Ya3b q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Ya3a mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzE s msg dst).
{ assert(EvMid:YD mid ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Ya3c mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrT key top addresses Al Size)].
Qed.
End Storage.

End Words.
End Qc91.

Module QcxU.
 
Import Qalh QSR QrK Qj8 QaD.
Import QVP QbAX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yyh in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YaMU x z f args body ls rt r P lower YuB account_leaf 5 M _ _ _ Non
(YaL3 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End Words.
End QcxU.

Module QcOf.
 
Import Qaa7 Qalh QbAJ QbuV QbAK Qa7w Qbka Qb5k Qb5l QaD.
Import QVP QbAX Qc9Z Qc90 QcOe Qc91 QcxU.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=
forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->J frame call ->J frame y.

End Tail.

End Words.
End QcOf.

Module QcOg.
 
Import QbZx QSR Qalh QaZc Qj8 QaD.
Import QVP QbAX QcOf.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YH<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(YbCs call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep
(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.

End Words.
End QcOg.

Module QbH1.
 
Import QIR QMY QSR Qalz QaD Qj8 Qaz.
Import QVP.
Import QavX QZB Qaiq Qair QaCO.
Import Qcr QV7 Qbv QhN Qcv.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaub Qzv Qagl Q3N QSP QKu.
Section Words.
Context {Yj6:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya7N:forallb(phrase_tree_check YuB account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log /\w2n log+YH<=w2n tx /\
Yep tx log u /\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeM(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)b.
Lemma getter_plan: reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDq s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,YuB q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaU o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA t msg).
{ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-.
exact(YGS sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YUv input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdX body call Live body).
{ refine(YZN body call Live(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YaGc body call Live lower YuB account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End Words.
End QbH1.

Module Qc92.
 
Import Qazu Q0t Qa2 Qj8 QaD QIR QMY Qaz.
Import QVP QbH1.
Import QavX QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Section Words.
Context {Yj6:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)YkB=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YZ entry bs tx msg fence first owns ->Yh0 entry written second ->
loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZo o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(YbD _ _(Ybw _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.

End Words.
End Qc92.

Module QdMf.
 
Import QbxH QaSL QIR QMY Qb9 Qalh Qaz6.
Import QVP QbAX.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import QbuW.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah QbZy.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call /\Yc4 call tx) ->Yep tx log call ->(untouched_message msg)call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->(live z /\Yc4 z tx) /\Yep tx log z /\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YLr side bs tx msg)(record_offset row)=Word dst ->
YZ call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=YaC) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yep tx log z /\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(YhY call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some true)YaC Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End Words.
End QdMf.

Module Qc93.
 
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QVP QbH1.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynx root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
live larger en /\Yb5 32 larger hp /\(Yc4 s tx ->Yc4 en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(Yl8 _ hq hp Hq H)as ->.
destruct(YbNm s t hp clen _ _ _ ret Ms H Cap Clen(Yabk start s M Base Root)Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymq hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YF)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:YZ en bs tx msg fence first larger).
{ refine(Ya83 s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold YA].
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End Words.
End Qc93.

Module QdMg.
 
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QVP QbH1.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.
Import QVP Qc93.
Section Words.
Context {Yj6:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\Yc4 x tx in
(forall en x y v dst desc,reached root s YiA en ->reached YiA en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc4(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y(_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YbNk en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))
(message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YP _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd4 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End Words.
End QdMg.

Module QdMh.
 
Import QaO.
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QbH1.
Import Qagk Qa3 QaV QbC QfG.
Import Qb5n Qb5o QaGX QrW QaOI QaFH Qqw Qd7 QaW QdI QaA Qas Qh5 QJ.
Import QVP QdMg.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.
Import QVP Qc93.
Section Words.
Context {Yj6:MessageWords}.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy call ->
reached Ycy call YiC hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach YiC hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YG child ->(forall a len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbH bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycy call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->Yc4 x tx ->(live R y /\Yc4 y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YaNu call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(Yaig hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcG u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ykg)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiA en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X & RX)EvalX.
pose proof(YaN _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp /\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End Words.
End QdMh.

Module QdMi.
 
Import Qazu QaRn Qalz QCT QDp QaT.
Import QVP QbH1.
Import QZB.
Import QbZB Qb5p QIr Q3N Qm9 QRV QW1 QAy QT9.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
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
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(Yc4 en tx ->Yc4 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(Yc4 en tx ->Yc4 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Ybpp start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDb s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y1w en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YbJL start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG en u tx(proj1 Map)Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(Yx3 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvT dst key val value
Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YP _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.

End Words.
End QdMi.

Module QdMj.
 
Import Qazu QSR Qalz Qj8.
Import QVP QbH1.
Import QavX QZB Qaiq QOx.
Import Qbo QbZD.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaub Qzv Qagl Q3N QSP QKu.
Section Words.
Context {Yj6:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).


Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YG ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0 & Rows0);split;[|exact(YDq ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YbNo s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YP _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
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
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA y msg).
{ exact(YHT sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(Yl8 sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGS sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.

End Words.
End QdMj.

Module QdMk.
 
Import Qbma Qazu Qa2 Qj8 QaD Qah.
Import QVP QbH1.
Import QavX QZB Qaiq QOx.
Import QU.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatG Qagk QaFH Qazq QXd QdP.

Import Qbsm Qa95 QbeT Ql2 Qtl Qah Qig Qcr QaR Qes Qa9 Qh5.
Section Words.
Context {Yj6:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yy ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->
YG child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0 /\len=24)in
live entry /\Yc4 entry tx ->cache_below entry written ->
(live t /\Yc4 t tx) /\cache_below t written /\
(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0)Below.
pose proof(YbnD head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Ybbz head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(Yayr _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Yoy _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(YvM entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YbRR entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End Words.
End QdMk.

Module QdMl.
 
Import Qazu Qbsn QaSL Qalz Qf8 Qaz QaT QaO.
Import QVP QbH1 Qc92.
Import QavX QZB Qair.
Import Qay9 QpP.
Import QatG Qh5.
Import QbC QU Qao.
Import Qbso QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import QXd QbZG QOr QakV QaB QEc QlG QbuW QaA Qas QwC QcT QfT.
Section Words.
Context {Yj6:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ymj x ->
QJ.entry_call x(strlit "recover_authority")[Ytu]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in

(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x /\Yc4 x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Ykn owns key)written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\Yc4 t tx /\Yb5 20(Ykn owns key)key /\
(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Ymj(strlit "recover_authority")[Ytu])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Ymj child[Ytu]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YP _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YP _ _ _ _ Run Mx).
destruct(Ydi u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(YbaP call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaB _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(YTh warm_addresses call mid None(proj1 Mc)SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(YA0 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:YZ sub bs tx msg fence first(Ykn owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(YyX z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Ykn owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final & RowsF).
pose proof(YP _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDq fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Ymj[Ytu]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.

End Words.
End QdMl.
